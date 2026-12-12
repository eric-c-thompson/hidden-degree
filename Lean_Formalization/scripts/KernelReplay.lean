import Lean.Replay
import Lean.Util.CollectAxioms

/-! Recheck all project constants with Lean's bundled kernel replay.
The source module index includes private declarations and recursors. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let target := (args.headD "HiddenDegree").toName
  let mut external : Array Import := #[]
  let mut todo := [target]
  let mut seen : NameSet := {}
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut modules : List (Name × List Name × Std.HashMap Name ConstantInfo) := []
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    unless seen.contains m do
      seen := seen.insert m
      let (data, _) ← readModuleData (← findOLean m)
      if data.isModule then throw (IO.userError s!"unexpected split module {m}")
      for imp in data.imports do
        if Name.isPrefixOf `HiddenDegree imp.module then
          todo := imp.module :: todo
        else if !external.any (·.module == imp.module) then
          external := external.push imp
      let mut verified := 0
      let mut compilerOnly := 0
      let mut group : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          compilerOnly := compilerOnly + 1
          continue
        if ci matches .axiomInfo _ then
          throw (IO.userError s!"unexpected project axiom {ci.name}")
        localDecls := localDecls.insert ci.name ci
        group := group.insert ci.name ci
        verified := verified + 1
      IO.println s!"{m}: {verified} logical constants submitted, {compilerOnly} unsafe/partial compiler declarations excluded"
      let deps := data.imports.toList.map (·.module) |>.filter (Name.isPrefixOf `HiddenDegree)
      modules := (m,deps,group) :: modules
  if localDecls.isEmpty then throw (IO.userError "empty project replay")
  let mut rebuilt ← importModules external {}
  let mut doneModules : NameSet := {}
  let mut repeated : Array Name := #[]
  while !modules.isEmpty do
    let (ready, pending) := modules.partition (fun entry => entry.2.1.all doneModules.contains)
    if ready.isEmpty then throw (IO.userError "cyclic project module dependency")
    for (m, _, consts) in ready do
      let mut fresh : Std.HashMap Name ConstantInfo := {}
      for (n, ci) in consts do
        if let some previous := rebuilt.toKernelEnv.find? n then
          -- Lean can realize the same generated equation theorem in different
          -- modules. Check each additional proof body under an unused name.
          match previous, ci with
          | .thmInfo old, .thmInfo new =>
            unless old.type == new.type && old.levelParams == new.levelParams do
              throw (IO.userError s!"incompatible repeated theorem {n}")
            let alias := Name.num `HiddenDegreeReplayCopy repeated.size
            repeated := repeated.push alias
            fresh := fresh.insert alias (.thmInfo {new with name := alias, all := [alias]})
          | _, _ => throw (IO.userError s!"unexpected repeated non-theorem {n}")
        else fresh := fresh.insert n ci
      let checked ← rebuilt.replay fresh
      -- Each module has a separate namespace for elaborator-generated private
      -- helper names. Carry only the fully checked kernel environment forward.
      rebuilt := Environment.ofKernelEnv checked.checked.get
      doneModules := doneModules.insert m
    modules := pending
  for (n, _) in localDecls do
    unless (rebuilt.toKernelEnv.find? n).isSome do throw (IO.userError s!"missing replayed constant {n}")
  let audit : Lean.CollectAxioms.M Unit := do
    for (n, _) in localDecls do Lean.CollectAxioms.collect n
    for n in repeated do Lean.CollectAxioms.collect n
  let (_, closure) := (audit.run rebuilt).run {}
  for ax in closure.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw (IO.userError s!"disallowed transitive axiom {ax}")
  IO.println s!"Transitive axioms over all project logical constants: {closure.axioms}"
  IO.println s!"Kernel replay accepted {localDecls.size} distinct project constants and {repeated.size} additional generated theorem copies."
