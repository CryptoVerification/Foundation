module

public import Foundation.Oracle.ServiceCompiler

/-!
# The execution contract of a linked service

The local contract of a linked service implies a complete joint law for
arbitrary certified callers. A separate induction accounts for the elapsed
time, both histories and the high-water mark of the physical frames.
-/

@[expose] public section

namespace CryptoOracle.Interactive.ServiceCompiler
open Foundation.Probability

variable {Q R A S U V : Type}

abbrev Exchange (S R U V : Type) := S × R × List (U × V)
abbrev Interface (Q R S U V : Type) := S → Q → PMF (Exchange S R U V)

def Reply.erase (r : Reply S U V) : Exchange S Buffer U V :=
  (r.state, r.response, r.calls)

def Codec.packet (wire : Codec Q R A) (e : Exchange S R U V) : Exchange S Buffer U V :=
  (e.1, wire.response e.2.1, e.2.2)

def Matches (wire : Codec Q R A) (h : Handler S U V) (spec : Interface Q R S U V) : Prop :=
  ∀ s q, (h s (wire.query q)).map Reply.erase = (spec s q).map wire.packet

def Observation.push (raw : Buffer) (reply : Exchange S Buffer U V) (o : Observation S U V) :
    Observation S U V :=
  { o with rounds := ((raw, reply.2.1), reply.2.2) :: o.rounds }

/-- Reference law on the complete encoded answer, the private state,
and the two synchronized transcripts. -/
noncomputable def reference (wire : Codec Q R A) (spec : Interface Q R S U V) :
    Program Q R A → S → PMF (Observation S U V)
  | .done a, s => PMF.pure ⟨wire.answer a, s, []⟩
  | .coin k, s => sampleBit.bind fun b => reference wire spec (k b) s
  | .query q k, s =>
      (spec s q).bind fun r => (reference wire spec (k r.2.1) r.1).map
        (Observation.push (wire.query q) (wire.packet r))

variable {wire : Codec Q R A} {code : Code} {space fuel : Nat} {c : Frame} {p : Program Q R A}
  {h : Handler S U V} {spec : Interface Q R S U V}

abbrev read : Option (Finish S U V) → Option (Observation S U V) :=
  Option.map Finish.toObservation

private theorem read_charge (c : Frame) (n : Nat) :
    read ∘ Option.map (charge (S := S) (U := U) (V := V) c n) = read := by
  funext x
  cases x <;> rfl

theorem Implements.law (impl : Implements wire code space fuel c p)
    (size : S → Nat) (matchService : Matches wire h spec) (s : S) :
    (execute code size h fuel c s).map read =
      (reference wire spec p s).map some := by
  induction impl generalizing s with
  | submit room ready => simp [execute, ready, reference, PMF.pure_map, read]
  | localStep room step tail ih =>
    rw [execute, step, PMF.map_comp, read_charge]
    exact ih s
  | @coin fuel c zero one k room step tail ih =>
    rw [execute, step, reference, PMF.map_bind, PMF.map_bind]
    congr 1
    funext b
    rw [PMF.map_comp, read_charge]
    exact ih b s
  | @query fuel c m q k room ready tail ih =>
    rw [execute, ready, reference, PMF.map_bind, PMF.map_bind]
    let follow := fun e : Exchange S Buffer U V =>
      ((execute code size h fuel (resume c m (wire.query q) e.2.1) e.1).map read).map
        (Option.map (Observation.push (wire.query q) e))
    calc
      _ = ((h s (wire.query q)).map Reply.erase).bind follow := by
        rw [PMF.bind_map]
        congr 1
        funext reply
        dsimp only [Function.comp_apply, follow, Reply.erase]
        rw [PMF.map_comp, PMF.map_comp]
        congr 1
        funext x
        cases x <;> rfl
      _ = _ := by
        rw [matchService, PMF.bind_map]
        congr 1
        funext e
        dsimp only [Function.comp_apply, follow, Codec.packet]
        rw [ih, PMF.map_comp, PMF.map_comp]
        rfl

theorem Implements.linked_law (v : Vector) (input : Buffer)
    (impl : Implements wire code space fuel (.initial () input) p)
    (size : S → Nat) (handlers : Vector → Handler S U V)
    (hs : Matches wire (handlers v) spec) (s : S) :
    (run ((compiler v).run code) size handlers fuel input s).map read =
      (reference wire spec p s).map some := by
  change (run (link v code) _ _ _ _ _).map read = _
  rw [run_link]
  exact impl.law size hs s

end CryptoOracle.Interactive.ServiceCompiler
