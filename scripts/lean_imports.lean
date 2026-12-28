module

import Lean.Data.Json
import Lean.Elab.Import

/-- Read one path per line. Report both dependencies and visibility using Lean's header parser. -/
public def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    let input := Lean.Parser.mkInputContext (← IO.FS.readFile path) path
    let (header, _, messages) ← Lean.Parser.parseHeader input
    if messages.hasErrors then throw (IO.userError s!"Invalid Lean header in {path}")
    unless Lean.Elab.HeaderSyntax.isModule header do
      throw (IO.userError s!"Missing module header in {path}")
    let deps := Lean.Elab.HeaderSyntax.imports header (includeInit := false)
    let imports := deps.map fun dep =>
      let kind := if dep.isMeta then "meta" else if dep.isExported then "public" else "private"
      (dep.module.toString, kind)
    IO.println (Lean.toJson imports).compress
