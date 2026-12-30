module

public import Foundation.Isogeny.SQIsign.Transport
public import Foundation.Isogeny.SQIsign.Counters
public import Foundation.Isogeny.SQIsign.Retry

/-!
# Changing the ideal representative before deriving a public key

The original geometric realization fixes the target curve. The quotient
for the new ideal is constructed by transport and its Frobenius
compatibility follows from the scalar formula on the source.
-/

@[expose] public section

namespace SQIsign.Deuring

open Isogeny Isogeny.Modulus Hints

variable {G H D : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup D]

theorem change {p n m : Nat} [Modulus p] (ρ : Quat.order p →+* AddMonoid.End G)
    {x y : ℤ} (ok : Quat.valid p n x y) {β : Quat.order p}
    (hb : β ∈ Quat.inert p n x y) (hn : 0 < n) (hm : 0 < m)
    (out : Quat.Presented (pair (Quat.bar β) m) m)
    (h : Quat.norm p β.val = (n : ℚ) * m)
    (divide : Function.Surjective fun P : G => (n*m) • P)
    (φ : G →+ H) (onto : Function.Surjective φ)
    (ker : φ.ker = kernel ρ (Quat.inert p n x y)) :
    ∃ ψ : G →+ H, Function.Surjective ψ ∧ ψ.ker = kernel ρ (pair (Quat.bar β) m) ∧
      ∀ P, ψ (ρ β P) = m • φ P := by
  let J := kernel ρ (pair (Quat.bar β) m)
  obtain ⟨E,link,_⟩ := transport ρ ok hb hn hm out h divide
  let T := (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ onto)
  let f := E.symm.trans T
  refine ⟨f.toAddMonoidHom.comp (QuotientAddGroup.mk' J),
    f.surjective.comp (QuotientAddGroup.mk'_surjective J), ?_, ?_⟩
  · ext P
    change f (QuotientAddGroup.mk' J P) = 0 ↔ P ∈ J
    rw [map_eq_zero_iff _ f.injective, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
  · intro P
    change T (E.symm (QuotientAddGroup.mk' J (ρ β P))) = _
    rw [← link, E.symm_apply_apply, ← map_nsmul]
    rfl

/-- From a successful norm proposal through the change of ideal in 4.79,
to the rational public key and the change-of-basis postcondition of 3.22. -/
theorem converted_key {s : Parameters} [Modulus s.p] {k c b n m r : Nat} {T : Base.Data}
    {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (cert : Base.Verified s k c T B) (period : Base.Period c b) (small : 2 * c ≤ 2 ^ (k + 1))
    (pos : 0 < s.bits) (A : Field.Curve s.p) (nz : A.val ≠ 0)
    (u : Rational (Points (0 : K s.p)) G) (v : Rational (Points A.val) H)
    (w : Rational (Other A.val) D)
    (ρ : Quat.order s.p →+* AddMonoid.End G) (realizes : Realizes u ρ)
    (odd : Odd n) (hr : r < n) (x : Fin n) (root : n ∣ r^2 + 4*x.val^2 + s.p)
    (sign : Bool) (β : Quat.order s.p)
    (hb : β ∈ Quat.inert s.p n x.val (Quat.ordinate n r sign))
    (hm : Odd m) (cop : m.Coprime s.p) (out : Quat.Presented (pair (Quat.bar β) m) m)
    (h : Quat.norm s.p β.val = (n : ℚ) * m)
    (divide : Function.Surjective fun P : G => (n*m) • P)
    (φ : G →+ H) (onto : Function.Surjective φ)
    (ker : φ.ker = kernel ρ (Quat.inert s.p n x.val (Quat.ordinate n r sign)))
    (eq : ∀ P, v.frob (φ P) = φ (u.frob P))
    (π : H →+ D) (surj : Function.Surjective π) (comm : ∀ Q, w.frob (π Q) = π (v.frob Q))
    (bounds : SearchBound A.val) :
    let J := pair (Quat.bar β) m
    Quat.HasNorm J m ∧ ∃ (ψ : G →+ H) (f : Points (0 : K s.p) →+ Points A.val)
      (P : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2))),
      ψ.ker = kernel ρ J ∧ (∀ a, ψ (ρ β a) = m • φ a) ∧
      (∀ a, v.inc (f a) = ψ (u.inc a)) ∧ P.p = f (Base.restrict B cert.parameters.challenge).p ∧
      P.q = f (Base.restrict B cert.parameters.challenge).q ∧ Key.Issued s A P := by
  intro J
  have valid := (Quat.proposal odd hr x root sign).2
  have mp : 0 < m := by rw [Nat.odd_iff] at hm; omega
  obtain ⟨ψ,onto',ker',link⟩ := change ρ valid hb (by omega) mp out h divide φ onto ker
  have scalarH (Q : H) : v.frob Q = -(s.p • Q) := by
    obtain ⟨P,rfl⟩ := onto Q
    rw [eq, scalar realizes, map_neg, map_nsmul]
  have eq' (P : G) : v.frob (ψ P) = ψ (u.frob P) := by
    rw [scalarH, scalar realizes, map_neg, map_nsmul]
  have issued := key cert period small pos A nz u v ρ J hm
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    ψ onto' ker' eq' (marked_exponent realizes v φ onto eq w π surj comm) bounds.witness
  obtain ⟨f,P,rest⟩ := issued
  exact ⟨out.norm mp cop, ψ, f, P, ker', link, rest⟩

/-- Instantiate the conversion with a supported output of the bounded
direct sampler. Its actual two output residues determine the new kernel. -/
theorem sampled_key {s : Parameters} [Modulus s.p] {k c b n m r M limit : Nat} {T : Base.Data}
    {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (cert : Base.Verified s k c T B) (period : Base.Period c b) (small : 2 * c ≤ 2 ^ (k + 1))
    (pos : 0 < s.bits) (A : Field.Curve s.p) (nz : A.val ≠ 0)
    (u : Rational (Points (0 : K s.p)) G) (v : Rational (Points A.val) H)
    (w : Rational (Other A.val) D)
    (ρ : Quat.order s.p →+* AddMonoid.End G) (realizes : Realizes u ρ)
    (odd : Odd n) (hr : r < n) (x : Fin n) (root : n ∣ r^2 + 4*x.val^2 + s.p)
    (sign : Bool)
    {z : Quat.Coeff} {a d : ℤ} (μ : PMF Quat.Coeff)
    (sample : ∀ t ∈ μ.support, Quat.entry s.p t ∈ Quat.inert s.p n x.val (Quat.ordinate n r sign))
    (primitive : ∀ t ∈ μ.support, Quat.trial s.p n M t = some (z,m,a,d) →
      (Quat.content t).Coprime n)
    (run : some (z,m,a,d) ∈ (Quat.retry (μ.map (Quat.trial s.p n M)) limit).support)
    (even : 2 ∣ M) (cop : m.Coprime s.p)
    (divide : Function.Surjective fun P : G => (n*m) • P)
    (φ : G →+ H) (onto : Function.Surjective φ)
    (ker : φ.ker = kernel ρ (Quat.inert s.p n x.val (Quat.ordinate n r sign)))
    (eq : ∀ P, v.frob (φ P) = φ (u.frob P))
    (π : H →+ D) (surj : Function.Surjective π) (comm : ∀ Q, w.frob (π Q) = π (v.frob Q))
    (bounds : SearchBound A.val) :
    let β := Quat.entry s.p z
    let J := Quat.inert s.p m a d
    Quat.HasNorm J m ∧ ∃ (ψ : G →+ H) (f : Points (0 : K s.p) →+ Points A.val)
      (P : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2))),
      ψ.ker = kernel ρ J ∧ (∀ a, ψ (ρ β a) = m • φ a) ∧
      (∀ a, v.inc (f a) = ψ (u.inc a)) ∧ P.p = f (Base.restrict B cert.parameters.challenge).p ∧
      P.q = f (Base.restrict B cert.parameters.challenge).q ∧ Key.Issued s A P := by
  obtain ⟨t,ht,trial⟩ := Quat.retry_witness μ limit _ run
  obtain ⟨_,hb,h,_,hm,ok,out,_⟩ := Quat.trial_spec (Quat.proposal odd hr x root sign).2
    (by omega) (sample t ht) (primitive t ht trial) trial
  have odd' : Odd m := Nat.coprime_two_right.mp (hm.of_dvd_right even)
  have issued := converted_key cert period small pos A nz u v w ρ realizes odd hr x root sign
    _ hb odd' cop ⟨a,d,ok,out⟩ h divide φ onto ker eq π surj comm bounds
  dsimp only at issued ⊢
  rw [out] at issued
  exact issued

end SQIsign.Deuring
