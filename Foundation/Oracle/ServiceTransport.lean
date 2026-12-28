module

public import Foundation.Oracle.ServiceExecution
public import Foundation.Probability.Events

/-!
# Transporting a linked service between representations

Change of representation for a linked controller. Refine only the
state stored between calls. Preserve each physical duration and reservation
together with the two histories, including through adaptive control flow.
-/

@[expose] public section

namespace CryptoOracle.Interactive.ServiceCompiler
open Foundation.Probability

variable {Q R A S T U V : Type}

def Reply.relabel (e : S → T) (r : Reply S U V) : Reply T U V :=
  ⟨e r.state, r.response, r.calls, r.time, r.peak⟩

def Finish.relabel (e : S → T) (f : Finish S U V) : Finish T U V :=
  ⟨⟨f.answer, e f.state, f.rounds⟩, f.time, f.peak⟩

variable {wire : Codec Q R A} {code : Code} {space fuel : Nat} {c : Frame}
  {p : Program Q R A} {h : Handler S U V} {spec : Interface Q R S U V}

theorem Matches.response (ok : Matches wire h spec) (s : S) (q : Q) (r : Reply S U V)
    (hr : r ∈ (h s (wire.query q)).support) : ∃ a, r.response = wire.response a := by
  have hs : r.erase ∈ ((h s (wire.query q)).map Reply.erase).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨r, hr, rfl⟩
  rw [ok, PMF.mem_support_map_iff] at hs
  obtain ⟨z, _, he⟩ := hs
  exact ⟨z.2.1, congrArg (fun x => x.2.1) he.symm⟩

theorem Implements.transport (impl : Implements wire code space fuel c p)
    (ok : Matches wire h spec) (e : S → T) (size : S → Nat) (size' : T → Nat)
    (saved : ∀ s, size' (e s) = size s) (h' : Handler T U V)
    (step : ∀ s q, h' (e s) (wire.query q) =
      (h s (wire.query q)).map (Reply.relabel e)) (s : S) :
    execute code size' h' fuel c (e s) =
      (execute code size h fuel c s).map (Option.map (Finish.relabel e)) := by
  induction impl generalizing s with
  | submit room ready =>
    simp only [execute, ready, saved, PMF.pure_map]
    rfl
  | localStep room hs tail ih =>
    simp only [execute, hs, ih, saved, PMF.map_comp]
    congr 1
    funext f
    cases f <;> rfl
  | coin room hs tail ih =>
    simp only [execute, hs, PMF.map_bind]
    congr 1
    funext b
    rw [ih, saved, PMF.map_comp, PMF.map_comp]
    congr 1
    funext f
    cases f <;> rfl
  | @query fuel c m q k room ready tail ih =>
    simp only [execute, ready, step, PMF.bind_map, PMF.map_bind]
    apply bind_congr_of_support
    intro r hr
    obtain ⟨a, ea⟩ := ok.response s q r hr
    dsimp only [Reply.relabel, Function.comp_apply]
    rw [ea, ih, PMF.map_comp, PMF.map_comp, ← ea]
    congr 1
    funext f
    cases f <;> rfl

end CryptoOracle.Interactive.ServiceCompiler
