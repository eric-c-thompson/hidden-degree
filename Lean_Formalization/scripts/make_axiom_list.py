"""Enumerate named mathematical theorems, including source-private helpers."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
HEADER = """import HiddenDegree
import Lean.Elab.Print

open Lean Elab Command in
elab "#private_axioms " id:ident : command => do
  let env ← getEnv
  let mut hits := 0
  for m in env.header.modules, data in env.header.moduleData do
    if Name.isPrefixOf `HiddenDegree m.module then
      for ci in data.constants do
        if privateToUserName? ci.name == some id.getId then
          hits := hits + 1
          elabCommand (← `(#print axioms $(mkCIdent ci.name)))
  unless hits == 1 do throwError "expected exactly one private theorem {id}"
"""


def theorem_inventory():
    for file in sorted((ROOT / "HiddenDegree").rglob("*.lean")):
        namespaces = []
        for line_no, line in enumerate(file.read_text(encoding="utf-8").splitlines(), 1):
            if match := re.fullmatch(r"namespace\s+(\S+)\s*", line):
                namespaces.append(match[1])
            elif namespaces and line.strip() == "end " + namespaces[-1]:
                namespaces.pop()
            match = re.match(r"^(private )?(?:theorem|lemma)\s+([^\s:{(]+)", line)
            if match:
                name = match[2]
                if name.startswith("_root_."):
                    name = name[len("_root_."):]
                else:
                    name = ".".join([*namespaces, name])
                yield file.relative_to(ROOT), line_no, bool(match[1]), name


def audit_source():
    commands = []
    previous = None
    for source, _, private, name in theorem_inventory():
        if previous != source:
            commands.append(f"\n-- {source.as_posix()}")
            previous = source
        command = "#private_axioms" if private else "#print axioms"
        commands.append(f"{command} {name}")
    return HEADER + "\n".join(commands) + "\n"


if __name__ == "__main__":
    (ROOT / "scripts/Axioms.lean").write_text(audit_source(), encoding="utf-8")
