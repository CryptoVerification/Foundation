module

public import Foundation.CHK.PPT.Time
public import Foundation.UC.PPT.Cost

/-!
# Finite cell programs as reactive machines

The same finite instruction tree runs at every security parameter. Fixed port shapes
route tagged messages. No user-supplied decoding function or probability law is code.
-/

@[expose] public section

namespace UC.PPT

open CHK.PPT Foundation.Probability

/-- Finite, statically wired interfaces. A sum consumes one routing tag. -/
inductive Shape where
  /-- A request cell and a response cell. -/
  | cell
  /-- A unit request with a one-bit answer. -/
  | poll
  /-- Send and receive a single bit. -/
  | bit
  /-- A request to one of two interfaces. -/
  | sum (l r : Shape)

namespace Shape

/-- Typed interface of a physical port. -/
def port : Shape → Port
  | .cell => ⟨Cell, fun _ => Cell⟩
  | .poll => ⟨Unit, fun _ => Bool⟩
  | .bit => ⟨Bool, fun _ => Bool⟩
  | .sum l r => l.port ⊞ r.port

/-- Convert a request to its tagged cell representation. -/
def pack : (i : Shape) → i.port.Request → Cell
  | .cell, q => q
  | .poll, _ => .nil
  | .bit, q => .bit q
  | .sum l _, .inl q => .stop (l.pack q)
  | .sum _ r, .inr q => .reply (r.pack q)

/-- Read a request and choose a destination at each sum. -/
def unpack : (i : Shape) → Cell → i.port.Request
  | .cell, q => q
  | .poll, _ => ()
  | .bit, q => q.test
  | .sum l r, q => if q.fst.test then .inr (r.unpack q.snd) else .inl (l.unpack q.snd)

theorem unpack_pack (i : Shape) (q : i.port.Request) : i.unpack (i.pack q) = q := by
  induction i with
  | cell | poll => rfl
  | bit => cases q <;> rfl
  | sum l r ih ik =>
    cases q with
    | inl q => exact congrArg Sum.inl (ih q)
    | inr q => exact congrArg Sum.inr (ik q)

/-- Encode the typed response as a cell. -/
def reply : (i : Shape) → (q : i.port.Request) → i.port.Reply q → Cell
  | .cell, _ => id
  | .poll, _ => Cell.bit
  | .bit, _ => Cell.bit
  | .sum l _, .inl q => l.reply q
  | .sum _ r, .inr q => r.reply q

/-- Read a response using the type of the pending request. -/
def decode : (i : Shape) → (q : i.port.Request) → Cell → i.port.Reply q
  | .cell, _ => id
  | .poll, _ => Cell.test
  | .bit, _ => Cell.test
  | .sum l _, .inl q => l.decode q
  | .sum _ r, .inr q => r.decode q

theorem decode_reply (i : Shape) (q : i.port.Request) (r : i.port.Reply q) :
    i.decode q (i.reply q r) = r := by
  induction i with
  | cell => rfl
  | poll | bit => cases r <;> rfl
  | sum l k ih ik =>
    cases q with
    | inl q => exact ih q r
    | inr q => exact ik q r

end Shape

/-- Interpret a cell trace against a typed, stateful port. -/
noncomputable def script (i : Shape) : Trace → Script i.port Cell
  | .ret x => .done x
  | .step p => .draw (PMF.pure ()) fun _ => script i p
  | .flip k => .draw sampleBit fun b => script i (k b)
  | .ask q k => .ask (i.unpack q) fun x => script i (k (i.reply _ x))

theorem script_cost (i : Shape) {p : Trace} {n : Nat} (h : p.Depth n) :
    Cost (script i p) n := by
  induction h with
  | ret => exact (Cost.done _).mono (Nat.zero_le _)
  | step _ ih => exact (Cost.draw ((Samples.pure ()).mono (Nat.zero_le 1))
      (fun _ => ih)).mono (by omega)
  | flip _ ih => exact (Cost.draw Samples.coin ih).mono (by omega)
  | ask _ _ ih => exact .ask _ fun x => ih _
  | weaken _ le ih => exact ih.mono le

/-- One program for every activation. The second output register is saved privately. -/
noncomputable def agent (i j : Shape) (p : Code) (n : Nat) : Converter i.port j.port where
  State := Cell
  init := PMF.pure .nil
  act q s := (script i (p.run n (.pair (j.pack q) s))).bind fun r =>
    .done (j.decode q r.fst, r.snd)

/-- A single program may adaptively activate either port before returning its verdict. -/
noncomputable def test (h a : Shape) (p : Code) (n : Nat) : Environment h.port a.port :=
  (script (.sum h a) (p.run n .nil)).bind fun r => .done r.test

/-- A local transition uses a sealed backend that always answers with the empty cell. -/
noncomputable def localStep (i : Shape) (p : Code) (n : Nat) : Handler i.port Cell :=
  fun q s => ((p.run n (.pair (i.pack q) s)).law closed).map fun r =>
    (i.decode q r.fst, r.snd)

/-- The honest and network programs share one private state cell. -/
noncomputable def world (h a : Shape) (p q : Code) (n : Nat) : World h.port a.port :=
  ⟨Cell, PMF.pure .nil, localStep h p n, localStep a q n⟩

theorem local_cost {p : Trace} {n : Nat} (h : p.Depth n) :
    Samples (p.law closed) n := by
  induction h with
  | ret => exact (Samples.pure _).mono (Nat.zero_le _)
  | step _ ih => exact ih.mono (Nat.le_succ _)
  | flip _ ih => exact (Samples.coin.bind ih).mono (by omega)
  | ask _ _ ih => exact (ih _).mono (Nat.le_succ _)
  | weaken _ le ih => exact ih.mono le

end UC.PPT
