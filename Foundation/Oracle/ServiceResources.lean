module

public import Foundation.Oracle.ServiceExecution

/-!
# Resource bounds along a service execution

Pathwise bounds for a service link. A caller frame remains allocated
during a service invocation. The elapsed time is the sum of the transitions
actually taken, and the peak includes the service's intermediate states.
Only the proof uses an invariant indexed by remaining caller fuel.
-/

@[expose] public section

namespace CryptoOracle.Interactive.ServiceCompiler
open Foundation.Probability

variable {Q R A S U V : Type} {wire : Codec Q R A} {code : Code}
  {space fuel : Nat} {c : Frame} {p : Program Q R A}
  {h : Handler S U V} {size : S → Nat}

abbrev Observation.calls (o : Observation S U V) := o.rounds.flatMap Prod.snd

/-- The separate trace meter can include per-entry delimiters. -/
def traffic (cost : U × V → Nat) (entries : List (U × V)) := (entries.map cost).sum

structure Limits (U V : Type) where
  time : Nat
  peak : Nat
  calls : Nat
  entry : U × V → Nat
  traffic : Nat

structure LocalBounds (wire : Codec Q R A) (h : Handler S U V) (size : S → Nat)
    (limit : Limits U V) (room : Nat) : Type where
  inv : Nat → S → Prop
  idle : ∀ n s, inv (n + 1) s → inv n s
  retained : ∀ n s, inv (n + 1) s → size s ≤ limit.peak
  access : ∀ n s, inv (n + 1) s → ∀ (code : Code) c m q,
    localSize c ≤ room → transition code c = .oracleCall m (false :: wire.query q) →
    ∀ r ∈ (h s (wire.query q)).support, inv n r.state ∧ r.time ≤ limit.time ∧
      r.peak ≤ limit.peak ∧ r.calls.length ≤ limit.calls ∧
        traffic limit.entry r.calls ≤ limit.traffic ∧
      ∃ response, r.response = wire.response response

structure Within (l : Limits U V) (room n : Nat) (f : Finish S U V) : Prop where
  elapsed : f.time ≤ n * (l.time + 1)
  storage : f.peak ≤ room + l.peak
  rounds : f.rounds.length ≤ n
  calls : f.calls.length ≤ n * l.calls
  bits : traffic l.entry f.calls ≤ n * l.traffic

namespace Within
variable {l : Limits U V}

theorem submit {s : S} (answer : Buffer) (hc : localSize c ≤ space) (hs : size s ≤ l.peak) :
    Within l space (fuel + 1) (⟨⟨answer, s, []⟩, 1, localSize c + size s⟩ : Finish S U V) := by
  constructor <;> simp [Observation.calls, traffic, Nat.succ_mul] <;> omega

theorem localStep {s : S} {f : Finish S U V} (ok : Within l space fuel f)
    (hc : localSize c ≤ space) (hs : size s ≤ l.peak) :
    Within l space (fuel + 1) (charge c (size s) f) := by
  obtain ⟨ht, hp, hr, hq, hb⟩ := ok
  constructor <;> simp only [charge, Nat.succ_mul] <;> omega

theorem query {raw : Buffer} {r : Reply S U V} {f : Finish S U V}
    (ok : Within l space fuel f) (hc : localSize c ≤ space)
    (ht : r.time ≤ l.time) (hp : r.peak ≤ l.peak) (hq : r.calls.length ≤ l.calls)
    (hb : traffic l.entry r.calls ≤ l.traffic) :
    Within l space (fuel + 1) (record c raw r f) := by
  obtain ⟨ht', hp', hr', hq', hb'⟩ := ok
  simp only [Observation.calls, traffic] at hq' hb' hb
  constructor <;> simp only [record, Observation.calls, List.length_cons, List.flatMap_cons,
    List.length_append, traffic, List.map_append, List.sum_append, Nat.succ_mul] <;> omega

end Within

theorem Implements.resources {l : Limits U V} (impl : Implements wire code space fuel c p)
    (contract : LocalBounds wire h size l space) (s : S) (inv : contract.inv fuel s)
    (out : Option (Finish S U V)) (reachable : out ∈ (execute code size h fuel c s).support) :
    ∃ f, out = some f ∧ Within l space fuel f := by
  induction impl generalizing s out with
  | submit room ready =>
    simp only [execute, ready, PMF.mem_support_pure_iff] at reachable
    exact ⟨_, reachable, Within.submit _ room (contract.retained _ s inv)⟩
  | localStep room step tail ih =>
    rw [execute, step, PMF.mem_support_map_iff] at reachable
    obtain ⟨next, hn, rfl⟩ := reachable
    obtain ⟨f, rfl, ok⟩ := ih s (contract.idle _ s inv) next hn
    exact ⟨_, rfl, ok.localStep room (contract.retained _ s inv)⟩
  | coin room step tail ih =>
    rw [execute, step, PMF.mem_support_bind_iff] at reachable
    obtain ⟨bit, _, hmap⟩ := reachable
    obtain ⟨next, hn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmap
    obtain ⟨f, rfl, ok⟩ := ih bit s (contract.idle _ s inv) next hn
    exact ⟨_, rfl, ok.localStep room (contract.retained _ s inv)⟩
  | query room ready tail ih =>
    rw [execute, ready, PMF.mem_support_bind_iff] at reachable
    obtain ⟨reply, hr, hmap⟩ := reachable
    obtain ⟨next, hn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmap
    obtain ⟨hi, ht, hp, hq, hb, a, ha⟩ := contract.access _ s inv code _ _ _ room ready reply hr
    rw [ha] at hn
    obtain ⟨f, rfl, ok⟩ := ih a reply.state hi next hn
    exact ⟨_, rfl, ok.query room ht hp hq hb⟩

end CryptoOracle.Interactive.ServiceCompiler
