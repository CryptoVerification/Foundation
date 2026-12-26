import Lean.Elab.Import
import Lean.Data.Json

/- Read module headers with the same parser as the pinned Lean compiler,
including nested comments and public imports. Input paths are one per line. -/
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    let (deps, _, messages) ← Lean.Elab.parseImports (← IO.FS.readFile path) (some path)
    if messages.hasErrors then throw (IO.userError s!"Invalid Lean header in {path}")
    IO.println (Lean.toJson (deps.map (·.module.toString))).compress
