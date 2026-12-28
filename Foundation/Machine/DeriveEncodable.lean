module

public import Mathlib.Logic.Encodable.Basic
public meta import Mathlib.Tactic.DeriveEncodable

/-!
# Computable encodings for machine instructions

Mathlib's deriving handler constructs private intermediate trees. Keep its auxiliary definitions
private and publish the checked encoder and decoder together as an opaque instance. Clients can
run both operations and use `Encodable.encodek` without depending on the choice of tree encoding.
-/

public meta section

namespace Machine.Encoding

open Lean Elab Command

/-- Derive an `Encodable` instance for a closed inductive type. The defining file needs
`import all Mathlib.Tactic.DeriveEncodable` so the handler can inspect its private tree type. -/
scoped elab "derive_encodable " type:ident : command => do
  let name ← resolveGlobalConstNoOverload type
  withScope (fun scope => { scope with
      isPublic := false
      currNamespace := scope.currNamespace ++ `Internal }) do
    unless ← Mathlib.Deriving.Encodable.mkEncodableInstance #[name] do
      throwErrorAt type "cannot derive an encoding for {name}"
  let inst := mkIdentFrom type <| Name.mkSimple s!"instEncodable{name.getString!}"
  elabCommand (← `(@[instance] public opaque $inst : Encodable $type := inferInstance))

end Machine.Encoding
