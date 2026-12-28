module

public import Foundation.CHK.PPT.Interface

/-!
# Decryption handlers

The IBE branch forwards at most one extraction. The signature branch extracts locally
and interrupts the suspended program on the first fresh, valid pair for the target key.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability Wire

/-- Reply with decryption failure and continue running the adversary. -/
def reject := (reply zero).code

/-- Apply the local decryption routine and tag its reply. -/
def finishDecrypt (L : Library) : Code :=
  .keep (.feed (.pair root.r root.l.r.r.l) L.decrypt) (reply root.r).code

/-- Refuse the target identity and forward extraction only for verified requests. -/
def forward (L : Library) : Code :=
  .branch (.feed (.pair root.l root.r.l) L.same) reject
    (.branch (.feed root.r L.verify)
      (.keep (.feed root.r.l .ask) (finishDecrypt L)) reject)

/-- Decrypt locally or interrupt with a fresh target-key pair. -/
def inspect (L : Library) : Code :=
  .branch (.feed root.r L.verify)
    (.branch (.feed (.pair root.l.l root.r.l) L.same)
      (.branch (.feed (.pair root.l.r.r root.r.r) L.fresh) (stop root.r.r).code reject)
      (.keep (.feed (.pair root.l.r.l root.r.l) L.extract) (finishDecrypt L))) reject

/-- Common per-request charge for either handler, including frame preparation. -/
def fee (t : Nat) := 4 * t + 100

variable {S : SignatureScheme ProbComp} {I : IBE S.PublicKey S.Message}
    {L : Library} {E : Layout S I} {n u : Nat} (cert : ImplementsLibrary L E n u)

private theorem reject_runs (o : Oracle) (n : Nat) (x : Cell) {m : Nat} (hm : 5 ≤ m) :
    Runs o (reject.run n x) m (PMF.pure (.reply .nil)) :=
  (Wire.runs (reply zero) o n x).mono hm

include cert

theorem decrypt_runs (o : Oracle) (x : Cell) (q : Ciphertext S) (k : Option I.PrivateKey) :
    Runs o ((finishDecrypt L).run n (.pair (.pair x (E.cipher q)) (opt E.key k)))
      (u + 20) (PMF.pure (.reply (E.answer (k.bind fun a => I.decrypt a q.2.1)))) := by
  unfold finishDecrypt
  refine Runs.keepOne (a := u + 10) (b := 6) (v := E.answer (k.bind fun a => I.decrypt a q.2.1))
    ?_ ?_ (by omega)
  · refine Runs.feed (a := u) ?_ ?_
    · exact (cert.decrypt k q.2.1).localize o
    · simp [cost]; omega
  · exact Wire.runs (reply root.r) _ _ _

omit cert in
open scoped Classical in
/-- Typed decryption reply computed by the forwarding handler. -/
noncomputable def response (I : IBE S.PublicKey S.Message)
    (answer : S.PublicKey → Option I.PrivateKey) (vk : S.PublicKey) (q : Ciphertext S) :=
  if q.1 = vk then none else if S.verify q.1 q.2.1 q.2.2 then
    (answer q.1).bind fun k => I.decrypt k q.2.1
  else none

theorem forward_runs (o : Oracle) (answer : S.PublicKey → Option I.PrivateKey)
    (ho : ∀ id, o (E.vk id) = some (opt E.key (answer id)))
    (vk : S.PublicKey) (q : Ciphertext S) :
    Runs o ((forward L).run n (.pair (E.vk vk) (E.cipher q))) (fee u)
      (PMF.pure (.reply (E.answer (response (S := S) I answer vk q)))) := by
  classical
  unfold forward fee
  refine Runs.branch (a := u + 7) (b := 3 * u + 85)
    (v := .bit (decide (q.1 = vk))) ?_ ?_ (by omega)
  · refine Runs.feed (a := u) ?_ ?_
    · exact (cert.same vk q.1).localize o
    · simp [cost]; omega
  · by_cases he : q.1 = vk
    · simp only [response, he, decide_true, Cell.bit, Cell.test, ↓reduceIte]
      exact reject_runs o n _ (by omega)
    · simp only [response, he, decide_false, Cell.bit, Cell.test, Bool.false_eq_true, ↓reduceIte]
      refine Runs.branch (a := u + 3) (b := 2 * u + 75)
        (v := .bit (S.verify q.1 q.2.1 q.2.2)) ?_ ?_ (by omega)
      · exact Runs.feed (a := u) ((cert.verify q).localize o) (by simp [cost]; omega)
      · cases hv : S.verify q.1 q.2.1 q.2.2 with
        | false =>
          simp only [Cell.bit, Cell.test, Bool.false_eq_true, ↓reduceIte]
          exact reject_runs o n _ (by omega)
        | true =>
          simp only [Cell.bit, Cell.test, ↓reduceIte]
          refine Runs.keepOne (a := 5) (b := u + 20) (v := opt E.key (answer q.1))
            ?_ ?_ (by omega)
          · refine Runs.feed (a := 1) ?_ (by decide)
            exact ⟨⟨Nat.zero_lt_one, _, ho q.1, trivial⟩, by
              change Trace.law o (.ask (E.vk q.1) .ret) = _
              simp [Trace.law, ho]⟩
          · exact decrypt_runs cert o _ q (answer q.1)

theorem inspect_runs (master : I.MasterKey) (vk : S.PublicKey)
    (prior : Option (OneTime.Pair S)) (q : Ciphertext S) :
    Runs closed ((inspect L).run n (.pair
      (.pair (E.vk vk) (.pair (E.master master) (opt E.signed prior))) (E.cipher q)))
      (fee u) (PMF.pure (reaction E.signed E.answer (simulated S I master vk)
        (flag S vk prior) q)) := by
  classical
  unfold inspect fee
  refine Runs.branch (a := u + 3) (b := 3 * u + 95)
    (v := .bit (S.verify q.1 q.2.1 q.2.2)) ?_ ?_ (by omega)
  · exact Runs.feed (a := u) (cert.verify q) (by simp [cost]; omega)
  · cases hv : S.verify q.1 q.2.1 q.2.2 with
    | false =>
      have hf : flag S vk prior q = none := by
        by_cases h : q.1 = vk
        · rw [h] at hv
          simp [flag, h, hv]
        · simp [flag, h]
      simp [reaction, hf, Cell.bit, Cell.test, simulated, decrypt, hv, Layout.answer, opt]
      exact reject_runs closed n _ (by omega)
    | true =>
      simp only [Cell.bit, Cell.test, ↓reduceIte]
      refine Runs.branch (a := u + 8) (b := 2 * u + 80)
        (v := .bit (decide (q.1 = vk))) ?_ ?_ (by omega)
      · exact Runs.feed (a := u) (cert.same vk q.1) (by simp [cost]; omega)
      · by_cases he : q.1 = vk
        · simp only [he, decide_true, Cell.bit, Cell.test, ↓reduceIte]
          refine Runs.branch (a := u + 9) (b := 6)
            (v := .bit (decide (some q.2 ≠ prior))) ?_ ?_ (by omega)
          · exact Runs.feed (a := u) (cert.fresh prior q.2) (by simp [cost]; omega)
          · rw [he] at hv
            by_cases hf : some q.2 = prior
            · simp [hf, reaction, flag, he, simulated, Cell.bit, Cell.test, Layout.answer, opt]
              exact reject_runs closed n _ (by omega)
            · simp [hf, reaction, flag, he, hv, Cell.bit, Cell.test]
              exact (Wire.runs (stop root.r.r) _ _ _).mono (by decide)
        · simp [reaction, flag, he, simulated, decrypt, hv, Cell.bit, Cell.test]
          refine Runs.keepOne (a := u + 9) (b := u + 20)
            (v := opt E.key (some (I.extract master q.1))) ?_ ?_ (by omega)
          · exact Runs.feed (a := u) (cert.extract master q.1) (by simp [cost]; omega)
          · exact decrypt_runs cert closed _ q (some (I.extract master q.1))

end CHK.PPT
