module

public import Foundation.Isogeny.SQIsign.Equivalent

/-!
# The ideal norm as a gcd, SQIsign Fact 20

A pair of elements with norms n² and nm, gcd(n,m)=1, supplies the
upper bound on the gcd. Divisibility of every product x conjugate(y)
supplies the opposite bound.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny Deuring

variable {p n m : Nat} [Modulus p]

/-- Divisibility characterizes the gcd without enumerating an infinite ideal. -/
def HasNorm (I : Ideal (order p)) (n : Nat) : Prop :=
  ∀ d : Nat, (∀ a ∈ I, ∃ k : ℤ, norm p a.val = (d : ℚ) * k) ↔ d ∣ n

theorem norm_divides {γ a : order p} (hg : ∃ t, γ * bar γ = n • t)
    (ha : a ∈ pair γ n) (hn : 0 < n) :
    ∃ k : ℤ, norm p a.val = (n : ℚ) * k := by
  obtain ⟨w,hw⟩ := divisible hg ha ha
  obtain ⟨⟨b,c,d,e⟩,rfl⟩ := entry_onto p w
  have h := congrArg Subtype.val hw
  have eq := conjugate p (star a.val)
  rw [star_star, show norm p (star a.val) = norm p a.val by simp [norm]] at eq
  change a.val * star a.val = n • embed p (b,c,d,e) at h
  rw [eq, nsmul_eq_mul] at h
  have real := congrArg QuaternionAlgebra.re h
  have tail := congrArg QuaternionAlgebra.imK h
  have ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [embed, ne] at tail
  refine ⟨b, ?_⟩
  simpa [embed, tail] using real

private theorem natural {d z : Nat} {k : ℤ} (h : (z : ℚ) = d * (k : ℚ)) : d ∣ z := by
  apply Int.ofNat_dvd.mp
  exact ⟨k, by exact_mod_cast h⟩

theorem norm_pair {γ β : order p} (hg : ∃ t, γ * bar γ = n • t)
    (hb : β ∈ pair γ n) (hn : 0 < n) (cop : n.Coprime m)
    (h : norm p β.val = (n : ℚ) * m) : HasNorm (pair γ n) n := by
  intro d
  constructor
  · intro all
    obtain ⟨k,hk⟩ := all β hb
    obtain ⟨l,hl⟩ := all n (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have a : d ∣ n*m := natural (k := k) (by rw [Nat.cast_mul, ← h, hk])
    have b : d ∣ n*n := natural (k := l) (by
      rw [← hl]
      change _ = norm p (n : B p)
      simp [norm, pow_two])
    have dvd := Nat.dvd_gcd b a
    rwa [Nat.gcd_mul_left, cop.gcd_eq_one, mul_one] at dvd
  · intro hd a ha
    obtain ⟨k,hk⟩ := norm_divides hg ha hn
    obtain ⟨r,hr⟩ := hd
    exact ⟨r*k, by rw [hk, hr]; push_cast; ring⟩

/-- The reduced norms before and after the conjugate-generator step. -/
theorem norms {x y : ℤ} (ok : valid p n x y) {β : order p}
    (hb : β ∈ inert p n x y) (hn : 0 < n) (hm : 0 < m) (cop : n.Coprime m)
    (h : norm p β.val = (n : ℚ) * m) :
    HasNorm (inert p n x y) n ∧ HasNorm (pair (bar β) m) m := by
  refine ⟨norm_pair (generator_divides ok) hb hn cop h, ?_⟩
  have eq : norm p (bar β).val = (m : ℚ) * n := by
    rw [mul_comm, ← h]
    simp [norm, bar]
  have aux : ∃ t, bar β * bar (bar β) = m • t := by
    refine ⟨(n : order p), ?_⟩
    rw [bar_bar, (scalar_norm β (n*m) (by simpa using h)).1,
      Nat.cast_mul, nsmul_eq_mul, Nat.cast_comm]
  exact norm_pair aux (Ideal.subset_span (Set.mem_insert _ _)) hm cop.symm eq

/-- The norm of any inert presentation prime to the characteristic.
The norm difference between γ+n·j and γ is np(n+1). -/
theorem inert_norm {x y : ℤ} (ok : valid p n x y) (hn : 0 < n)
    (cop : n.Coprime p) : HasNorm (inert p n x y) n := by
  intro d
  constructor
  · intro all
    let γ := generator p x y
    let j := entry p (0,-1,2,0)
    have hn' : (n : order p) ∈ inert p n x y :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hg : γ ∈ inert p n x y := Ideal.subset_span (Set.mem_insert _ _)
    obtain ⟨l,hl⟩ := all n hn'
    obtain ⟨k,hk⟩ := all γ hg
    obtain ⟨r,hr⟩ := all (γ + j*n) ((inert p n x y).add_mem hg
      (Ideal.mul_mem_left _ _ hn'))
    have a : d ∣ n*((n+1)*p) := natural (k := r-k) (by
      rw [Int.cast_sub, mul_sub, ← hr, ← hk]
      simp [norm, γ, j, generator, entry, embed]
      ring)
    have b : d ∣ n*n := natural (k := l) (by
      rw [← hl]
      change _ = norm p (n : B p)
      simp [norm, pow_two])
    have dvd := Nat.dvd_gcd b a
    have c : n.Coprime ((n+1)*p) :=
      Nat.Coprime.mul_right (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)) cop
    rwa [Nat.gcd_mul_left, c.gcd_eq_one, mul_one] at dvd
  · intro hd a ha
    obtain ⟨k,hk⟩ := norm_divides (generator_divides ok) ha hn
    obtain ⟨r,hr⟩ := hd
    exact ⟨r*k, by rw [hk, hr]; push_cast; ring⟩

theorem Presented.norm {J : Ideal (order p)} (out : Presented J m)
    (hm : 0 < m) (cop : m.Coprime p) : HasNorm J m := by
  obtain ⟨x,y,ok,rfl⟩ := out
  exact inert_norm ok hm cop

end SQIsign.Quat
