module

public import Foundation.Oracle.ServiceCompiler

/-!
# Size bounds for packets offered to a service

Every offered packet is already present in the encoded caller frame.
This also charges the final answer, which need not be a bounded query.
-/

public section

namespace CryptoOracle.Interactive.ServiceCompiler

theorem awaiting {code : Code} {c : Frame} {m : Machine.Configuration} {raw : Buffer}
    (h : transition code c = .oracleCall m raw) : c.control = .awaiting m raw := by
  cases hc : c.control with
  | awaiting machine request =>
    simp only [transition, hc, Transition.oracleCall.injEq] at h
    rw [h.1, h.2]
  | _ =>
    simp only [transition, hc] at h
    repeat' first | contradiction | split at h

theorem packet_length {code : Code} {c : Frame} {m : Machine.Configuration}
    {flag : Bool} {bits : Buffer}
    (h : transition code c = .oracleCall m (flag :: bits)) :
    bits.length ≤ localSize c := by
  have hc := awaiting h
  simp only [localSize, ConfigurationEncoding.frame, ConfigurationEncoding.frameFields,
    ConfigurationEncoding.control, ConfigurationEncoding.controlFields, hc,
    ConfigurationEncoding.awaiting, ConfigurationEncoding.bits,
      Machine.FiniteBitEncoding.prod_encode_length,
    Machine.FiniteBitEncoding.sum_encode_inr_length,
      Machine.FiniteBitEncoding.sum_encode_inl_length,
    id_eq, List.length_cons]
  omega

/-- Every supported answer of any backend must pass through the final
physical submission port of the certified caller. -/
theorem Implements.answer_length {Q R A State : Type} {wire : Codec Q R A}
    {code : Code} {space fuel : Nat} {c : Frame} {p : Program Q R A}
    (h : Implements wire code space fuel c p) (oracle : Oracle Q R State) (state : State)
    (out : Outcome Q R A State) (ho : out ∈ (p.run oracle state).support) :
    (wire.answer out.result).length ≤ space := by
  induction h generalizing state out with
  | submit room ready =>
    rw [Program.run, PMF.mem_support_pure_iff] at ho
    subst out
    exact (packet_length ready).trans room
  | localStep _ _ _ ih => exact ih state out ho
  | coin _ _ _ ih =>
    rw [Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨bit, _, hs⟩ := ho
    exact ih bit state out hs
  | query _ _ _ ih =>
    rw [Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨response, _, hm⟩ := ho
    obtain ⟨tail, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
    exact ih response.2 response.1 tail ht

end CryptoOracle.Interactive.ServiceCompiler
