module

public import Foundation.Oracle.ServiceResources

/-!
# Reachability during service calls

Reachability for every active caller frame, with a suspended caller
at each possible service entry. There is no dependence on the program
being simulated or on a chosen result of the execution in this relation.
-/

@[expose] public section

namespace CryptoOracle.Interactive.ServiceCompiler

variable {Q R A S U V : Type}

inductive Reached (code : Code) (h : Handler S U V) (fuel : Nat) (start : Frame) (initial : S) :
    Nat → Frame → S → Prop where
  | start : Reached code h fuel start initial fuel start initial
  | localStep {t c s d} (prev : Reached code h fuel start initial (t + 1) c s)
      (step : transition code c = .deterministic d) :
      Reached code h fuel start initial t d s
  | coin {t c s zero one} (prev : Reached code h fuel start initial (t + 1) c s)
      (step : transition code c = .random zero one) (b : Bool) :
      Reached code h fuel start initial t (if b then one else zero) s
  | response {t c s machine raw r} (prev : Reached code h fuel start initial (t + 1) c s)
      (step : transition code c = .oracleCall machine (false :: raw))
      (reply : r ∈ (h s raw).support) :
      Reached code h fuel start initial t (resume c machine raw r.response) r.state

variable {wire : Codec Q R A} {code : Code} {room fuel : Nat} {start : Frame}
  {p : Program Q R A} {h : Handler S U V} {size : S → Nat} {l : Limits U V}
  {initial s : S} {t : Nat} {c : Frame}

theorem Implements.frame_bound (impl : Implements wire code room t c p) : localSize c ≤ room := by
  cases impl <;> assumption

theorem Implements.packet (impl : Implements wire code room t c p)
    {m : Machine.Configuration} {raw : Buffer}
    (step : transition code c = .oracleCall m (false :: raw)) :
    ∃ q, raw = wire.query q := by
  cases impl with
  | query _ ready _ =>
    rw [step, Transition.oracleCall.injEq, List.cons.injEq] at ready
    exact ⟨_, ready.2.2⟩
  | _ => simp_all

/-- The residual caller is always typed, even after an arbitrary sequence
of supported responses. Thus its next packet can never use a malformed
code path of the service. -/
theorem Reached.residual (path : Reached code h fuel start initial t c s)
    (impl : Implements wire code room fuel start p)
    (contract : LocalBounds wire h size l room) (inv : contract.inv fuel initial) :
    (∃ rest, Implements wire code room t c rest) ∧ contract.inv t s := by
  induction path with
  | start => exact ⟨⟨_, impl⟩, inv⟩
  | localStep prev step ih =>
    obtain ⟨⟨rest, hw⟩, hs⟩ := ih
    refine ⟨?_, contract.idle _ _ hs⟩
    cases hw with
    | localStep _ ready tail =>
      rw [step, Transition.deterministic.injEq] at ready
      rw [ready]
      exact ⟨_, tail⟩
    | _ => simp_all
  | coin prev step b ih =>
    obtain ⟨⟨rest, hw⟩, hs⟩ := ih
    refine ⟨?_, contract.idle _ _ hs⟩
    cases hw with
    | coin _ ready tail =>
      rw [step, Transition.random.injEq] at ready
      rw [ready.1, ready.2]
      exact ⟨_, tail b⟩
    | _ => simp_all
  | @response t c s machine raw r prev step reply ih =>
    obtain ⟨⟨rest, hw⟩, hs⟩ := ih
    cases hw with
    | @query _ _ m q k hc ready tail =>
      have eq := step.symm.trans ready
      rw [Transition.oracleCall.injEq, List.cons.injEq] at eq
      rw [eq.2.2] at reply
      obtain ⟨hi, _, _, _, _, a, ha⟩ := contract.access _ s hs code c m q hc ready r reply
      rw [eq.1, eq.2.2, ha]
      exact ⟨⟨_, tail a⟩, hi⟩
    | _ => simp_all

end CryptoOracle.Interactive.ServiceCompiler
