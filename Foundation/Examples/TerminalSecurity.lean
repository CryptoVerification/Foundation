module

public import Foundation.Crypto.Meta.General.TerminalExtraction
public import Foundation.Examples.LogicAudit
public import Foundation.Symmetric.PRG.Terminal

meta import Foundation.Crypto.Meta.General.TerminalExtraction
meta import Foundation.Examples.LogicAudit
meta import Foundation.Symmetric.PRG.Terminal

/-!
# Terminal observations with zero queries

Semantic-only zero-query observations and executable examples for the
terminal calculus. The observer in the zero-query rule sees just the result.
-/

@[expose] public section

namespace Foundation.Examples.TerminalSecurity

open Crypto.Terminal CryptoOracle Foundation.Probability
open Foundation.Symmetric
open scoped ENNReal

namespace ZeroQuery

variable {Q R A S T : Type}

/-- Each rule records its own checked query bound. It carries no execution
time, machine code or final-state equality. -/
abbrev presentation (Q R A : Type) : Foundation.Logic.Presentation where
  Judgment := Program Q R A
  Rule := {p : Program Q R A // p.BoundedQueries 0}
  arity _ := 0
  premise _ := Fin.elim0
  conclusion r := r.1

def closed {p : Program Q R A} (h : p.BoundedQueries 0) :
    Foundation.Logic.Derivation (presentation Q R A) (.empty _) p :=
  Foundation.Logic.Derivation.cutRule (T := presentation Q R A) ⟨p, h⟩
    (fun i => Fin.elim0 i)

theorem closed_iff (p : Program Q R A) :
    Nonempty (Foundation.Logic.Derivation (presentation Q R A) (.empty _) p) ↔
      p.BoundedQueries 0 := by
  constructor
  · rintro ⟨d⟩
    let model : Foundation.Logic.Model (presentation Q R A) :=
      ⟨fun t => t.BoundedQueries 0, fun r _ => r.2⟩
    exact d.denote model (fun i => Fin.elim0 i)
  · exact fun h => ⟨closed h⟩

variable (left : Oracle Q R S) (right : Oracle Q R T) (s : S) (t : T)

noncomputable def results (p : Program Q R A) : Bool → PMF A
  | false => (p.run left s).map Outcome.result
  | true => (p.run right t).map Outcome.result

noncomputable def goal (p : Program Q R A) : CryptoGoal where
  Instance _ := Unit
  Adversary _ _ := A → PMF Bool
  advantage _ _ observe :=
    probabilityGap (eventProb ((results left right s t p false).bind observe) (· = true))
      (eventProb ((results left right s t p true).bind observe) (· = true))

/-- A proof-relevant model gives the observation law itself, including its
relation to the advantage, for every closed derivation. -/
noncomputable def model (A : Type) : Foundation.Logic.Model (presentation Q R A) where
  Carrier p := Exact (goal left right s t p) (fun _ => ())
  operation r _ := {
    observe := fun B b n => (results left right s t r.1 b).bind (B n)
    gap := fun _ _ => rfl
    equal := by
      intro B n
      exact congrArg (fun law => PMF.bind law (B n))
        (r.2.zero_run_result_eq left right s t) }

theorem advantage_zero {p : Program Q R A} (h : p.BoundedQueries 0) (B n) :
    advantageProfile (goal left right s t p) (fun _ => ()) B n = 0 :=
  ((closed h).denote (model left right s t A) (fun i => Fin.elim0 i)).zero B n

/-- Even the immediate return of a fixed result can preserve two distinct
hidden states. The rule cannot be post-composed with a state inspection. -/
theorem state_boundary (oracle : Oracle Unit Unit Bool) :
    let p : Program Unit Unit Unit := .done ()
    p.BoundedQueries 0 ∧
    (p.run oracle false).map Outcome.result = (p.run oracle true).map Outcome.result ∧
    (p.run oracle false).map Outcome.state ≠ (p.run oracle true).map Outcome.state := by
  refine ⟨.done _ _, Program.BoundedQueries.zero_run_result_eq (.done _ _) _ _ _ _, ?_⟩
  intro h
  simp only [Program.run, PMF.pure_map] at h
  have h' := congrArg (fun μ : PMF Bool => μ true) h
  simp at h'

end ZeroQuery

theorem occurrences (code : Machine.Program) :
    (Rules.run OneTimePad.Terminal.closed code).length = 0 ∧
    (Rules.run Generator.Terminal.proof code).map Prod.fst = [0, 0] := by
  rw [OneTimePad.Terminal.run, Generator.Terminal.run]
  exact ⟨rfl, rfl⟩

#guard (Rules.run OneTimePad.Terminal.closed ([.halt] : Machine.Program)).isEmpty
#guard (Rules.run Generator.Terminal.proof ([.halt] : Machine.Program)).map Prod.fst == [0, 0]

theorem no_closed_prg :
    ¬ Nonempty (Generator.Terminal.rules.Proof
      (.empty Generator.Terminal.rules.syntaxOf) .encryption) ∧
    ¬ Nonempty (Generator.Terminal.rules.Proof
      (.empty Generator.Terminal.rules.syntaxOf) .prg) := by
  rw [Generator.Terminal.closed_iff, Generator.Terminal.closed_iff]
  constructor <;> intro h <;> cases h

theorem old_no_closed {K : Crypto.CodeSystem}
    {L : Crypto.Language K} (P : Crypto.Params L)
    (a : Crypto.Claim P) :
    ¬ Nonempty ((ordinary P).Proof (.empty (ordinary P).syntaxOf) a) :=
  Crypto.Audit.no_unconditional_derivation P a

end Foundation.Examples.TerminalSecurity
