import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Data.Json

/-! Replay a topological block of project modules in an independent process.
The driver authenticates all predecessor objects before and after the run.
The target modules themselves must be absent from the imported environment. -/
open Lean

private def emit (fields : List (String × Json)) : IO Unit :=
  IO.println ("REPLAY " ++ (Json.mkObj fields).compress)

private def namesIn (path : String) : IO (Array Name) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  return (lines.map String.trim |>.filter (· != "") |>.map String.toName).toArray

private def logical (ci : ConstantInfo) := !ci.isUnsafe && !ci.isPartial

private def loadData (m : Name) : IO ModuleData := do
  let (data, _) ← readModuleData (← findOLean m)
  if data.isModule then throw (IO.userError s!"unsupported split local module {m}")
  return data

/-- Compare the types in the actual two object files. The driver requests
this check for every repeated logical constant name, including siblings
that are never imported together in an individual shard. -/
private def compareCopies (a b : Name) (ia ib : Nat) : IO Unit := do
  let ma ← loadData a
  let mb ← loadData b
  let some (.thmInfo x) := ma.constants[ia]? | throw (IO.userError "first copy is not a theorem")
  let some (.thmInfo y) := mb.constants[ib]? | throw (IO.userError "second copy is not a theorem")
  unless x.name==y.name && x.type==y.type && x.levelParams==y.levelParams do
    throw (IO.userError "repeated declarations have incompatible names, types or universes")
  emit [("event","copy"),("name",toJson x.name.toString),("first",toJson a.toString),("second",toJson b.toString)]

private def runShard (block prior external : Array Name) : IO Unit := do
  if block.isEmpty then throw (IO.userError "empty shard")
  let mut imports : Array Import := external.map (fun m => {module := m})
  let mut objects : Array ModuleData := #[]
  for m in block do
    unless Name.isPrefixOf `HiddenDegree m do throw (IO.userError s!"unexpected local name {m}")
    let data ← loadData m
    objects := objects.push data
    for dep in data.imports do
      if Name.isPrefixOf `HiddenDegree dep.module then
        if !block.contains dep.module then
          unless prior.contains dep.module do throw (IO.userError s!"unverified prerequisite {dep.module}")
          if !imports.any (·.module==dep.module) then imports := imports.push dep
      else unless external.contains dep.module do throw (IO.userError s!"unregistered external import {dep.module}")
  let mut env ← importModules imports {}
  for m in env.header.modules do
    if Name.isPrefixOf `HiddenDegree m.module then
      unless prior.contains m.module && !block.contains m.module do
        throw (IO.userError s!"unexpected project module in starting environment {m.module}")
      emit [("event","import"),("module",toJson m.module.toString)]
  let mut seen := prior
  -- The rebuilt environment only grows within this process. Share the
  -- visited set across modules so that each proof is traversed once.
  let mut closure : Lean.CollectAxioms.State := {}
  for m in block, data in objects do
    if seen.contains m then throw (IO.userError s!"repeated module {m}")
    for dep in data.imports do
      if Name.isPrefixOf `HiddenDegree dep.module && !seen.contains dep.module then
        throw (IO.userError s!"module out of order: {m} imports {dep.module}")
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    let mut audited : Array Name := #[]
    let mut skipped := 0
    for pos in [:data.constants.size] do
      let ci := data.constants[pos]!
      if !logical ci then
        skipped := skipped+1
        continue
      if ci matches .axiomInfo _ then throw (IO.userError s!"local axiom {ci.name}")
      for dep in ci.getUsedConstantsAsSet do
        if let some info := env.toKernelEnv.find? dep then
          unless logical info do throw (IO.userError s!"logical declaration {ci.name} refers to excluded constant {dep}")
      let mut n := ci.name
      let mut value := ci
      if let some existing := env.toKernelEnv.find? n then
        match existing,ci with
        | .thmInfo first,.thmInfo next =>
          unless first.type==next.type && first.levelParams==next.levelParams do
            throw (IO.userError s!"incompatible repeated theorem {n}")
          n := Name.num (Name.str m "_independentProofCopy") pos
          if (env.toKernelEnv.find? n).isSome || fresh.contains n then throw (IO.userError s!"replay alias collision {n}")
          value := .thmInfo {next with name := n, all := [n]}
        | _,_ => throw (IO.userError s!"unexpected repeated non-theorem {n}")
      if fresh.contains n then throw (IO.userError s!"duplicate on-disk declaration {n}")
      fresh := fresh.insert n value
      audited := audited.push n
      emit [("event","declaration"),("module",toJson m.toString),("position",toJson pos),
        ("name",toJson ci.name.toString),("copy",toJson (n != ci.name))]
    let checked ← env.replay fresh
    env := Environment.ofKernelEnv checked.checked.get
    for n in audited do
      unless (env.toKernelEnv.find? n).isSome do throw (IO.userError s!"missing kernel declaration {n}")
    let audit : Lean.CollectAxioms.M Unit := do
      for n in audited do Lean.CollectAxioms.collect n
    let (_, nextClosure) := (audit.run env).run closure
    closure := nextClosure
    for ax in closure.axioms do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do throw (IO.userError s!"unexpected axiom {ax}")
    emit [("event","module"),("module",toJson m.toString),("checked",toJson audited.size),("skipped",toJson skipped),
      ("axioms",toJson (closure.axioms.map Name.toString))]
    seen := seen.push m

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["shard",block,prior,ext] => runShard (← namesIn block) (← namesIn prior) (← namesIn ext)
  | ["compare",a,ia,b,ib] =>
    let some na := ia.toNat? | throw (IO.userError "invalid declaration index")
    let some nb := ib.toNat? | throw (IO.userError "invalid declaration index")
    compareCopies a.toName b.toName na nb
  | ["imports",mods] =>
    for m in ← namesIn mods do
      let data ← loadData m
      emit [("event","header"),("module",toJson m.toString),("total",toJson data.constants.size),
        ("logical",toJson (data.constants.filter logical).size),
        ("imports",toJson (data.imports.map (fun dep => dep.module.toString)))]
  | _ => throw (IO.userError "expected imports, shard, or compare mode")
