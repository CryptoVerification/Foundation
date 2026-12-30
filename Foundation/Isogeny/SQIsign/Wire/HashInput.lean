module

public import Foundation.Isogeny.SQIsign.Wire.Bridge
public import Foundation.Isogeny.SQIsign.Wire.Sizes

/-!
# Algorithm 3.3 hash input

The public hint is part of the address. The commitment uses only the
Montgomery coefficient, followed directly by all remaining message bytes.
-/

@[expose] public section

namespace SQIsign.Wire

/-- ASCII "SQI" without a terminating zero. -/
def domain : Bytes := [0x53, 0x51, 0x49]

variable (P : Parameters)

/-- Fixed-length part after the three-byte tag. -/
def header := (publicKey P).pair (coefficient P)

/-- Bytes absorbed before squeezing the challenge in Algorithm 3.3. -/
def hashInput (x : Key P) (a : Coefficient P) (m : Bytes) : Bytes :=
  domain ++ ((header P).write (x, a) ++ m)

/-- Read the fixed-width fields and return the *entire* remaining message. -/
def readInput (b : Bytes) : Option ((Key P × Coefficient P) × Bytes) :=
  if b.take 3 = domain then (header P).read (b.drop 3) else none

theorem readInput_iff (b : Bytes) (x : Key P) (a : Coefficient P) (m : Bytes) :
    readInput P b = some ((x, a), m) ↔ hashInput P x a m = b := by
  constructor
  · unfold readInput
    split
    · next h =>
      intro ok
      rw [hashInput, (header P).write_read _ _ _ ok, ← h, List.take_append_drop]
    · simp
  · rintro rfl
    rw [readInput, if_pos (show (hashInput P x a m).take 3 = domain from rfl)]
    exact (header P).read_write _ _

/-- Injection for variable public keys and arbitrary-length messages. -/
theorem hashInput_eq (x y : Key P) (a c : Coefficient P) (m n : Bytes) :
    hashInput P x a m = hashInput P y c n ↔ x = y ∧ a = c ∧ m = n := by
  rw [← readInput_iff, (readInput_iff _ _ _ _ _).mpr rfl]
  simp [eq_comm, and_assoc]

theorem hashInput_length (x : Key P) (a : Coefficient P) (m : Bytes) :
    (hashInput P x a m).length = 4 + 4 * fieldBytes P.p + m.length := by
  rw [hashInput, List.length_append, List.length_append, Codec.length]
  change 3 + ((fieldBytes P.p + fieldBytes P.p + 1 +
    (fieldBytes P.p + fieldBytes P.p)) + m.length) = _
  omega

theorem input_sizes : 4 + 4 * fieldBytes levelI.p = 168 ∧
    4 + 4 * fieldBytes levelIII.p = 260 ∧ 4 + 4 * fieldBytes levelV.p = 340 := by
  decide +kernel

namespace Interface

variable {S : Suite} (I : Interface S)

/-- Single-key address in the existing protocol, encoded as Algorithm 3.3. -/
def address (x : S.Key) (i : S.Curve × Bytes) : Bytes :=
  hashInput S.params (I.curve.put x.1, I.basis.put x.2) (I.curve.put i.1) i.2

theorem address_fields (x : S.Key) (a : S.Curve) (m : Bytes) :
    I.address x (a, m) = domain ++ (I.key x ++
      ((coefficient S.params).write (I.curve.put a) ++ m)) := by
  simp only [address, key, hashInput, header, Codec.pair, List.append_assoc]

theorem address_eq (x y : S.Key) (i j : S.Curve × Bytes) :
    I.address x i = I.address y j ↔ x = y ∧ i = j := by
  constructor
  · intro eq
    obtain ⟨e, f, g⟩ := (hashInput_eq S.params _ _ _ _ _ _).mp eq
    have hc : Function.Injective I.curve.put := fun _ _ h =>
      Option.some.inj (by rw [← I.curve.get_put, ← I.curve.get_put, h])
    have hb : Function.Injective I.basis.put := fun _ _ h =>
      Option.some.inj (by rw [← I.basis.get_put, ← I.basis.get_put, h])
    exact ⟨Prod.ext (hc (Prod.mk.inj e).1) (hb (Prod.mk.inj e).2), Prod.ext (hc f) g⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem address_injective (x : S.Key) : Function.Injective (I.address x) :=
  fun _ _ e => ((I.address_eq _ _ _ _).mp e).2

/-- Recognize the valid section for one key, without assuming all byte
strings contain a well-formed curve, key or tag. -/
def parse (x : S.Key) (b : Bytes) : Option (S.Curve × Bytes) := do
  let ((y, a), m) ← readInput S.params b
  if y = (I.curve.put x.1, I.basis.put x.2) then
    let u ← I.curve.get a
    return (u, m)
  else none

theorem parse_iff (x : S.Key) (b : Bytes) (i : S.Curve × Bytes) :
    I.parse x b = some i ↔ I.address x i = b := by
  constructor
  · intro h
    obtain ⟨⟨⟨y, a⟩, m⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    change (if y = _ then _ else none) = _ at h
    split at h
    · next eq =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      subst y
      rw [address]
      simp only [I.curve.put_get _ _ hu]
      exact (readInput_iff _ _ _ _ _).mp hr
    · contradiction
  · rintro rfl
    rw [parse, (readInput_iff _ _ _ _ _).mpr (show _ = I.address x i from rfl)]
    simp [I.curve.get_put]

@[simp] theorem parse_address (x : S.Key) (i : S.Curve × Bytes) :
    I.parse x (I.address x i) = some i := (I.parse_iff _ _ _).mpr rfl

end Interface
end SQIsign.Wire
