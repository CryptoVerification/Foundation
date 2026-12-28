module

public import Foundation.Machine.Rejection.SamplingSemantics

/-!
# A finite program for bounded rejection sampling

One finite program reads the number of trials from the input tape.
The prefix is a row of one bits followed by a zero. The zero is erased
to form a separator. Each attempt consumes the nearest available one by
overwriting it with zero. A failed attempt erases the whole candidate
while rewinding both heads. Consequently [] reports failure, while every
successful output retains the positive width of the modulus.
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling

open Foundation.Probability
set_option maxRecDepth 6000

def input (trials : Nat) (modulus : List Bool) : List Bool :=
  List.replicate trials true ++ false :: modulus

theorem input_length (trials : Nat) (modulus : List Bool) :
    (input trials modulus).length = trials + modulus.length + 1 := by
  simp [input, Nat.add_assoc]

def program : Program :=
  [-- Read the prefix and erase its terminator.
   .branch .input 48 3 1, .moveRight .input, .jump 0,             -- 0..2
   .erase .input, .moveRight .input,                              -- 3..4
   -- Require a nonempty modulus ending in one, then rewind.
   .branch .input 8 6 6, .moveRight .input, .jump 5,              -- 5..7
   .moveLeft .input, .branch .input 48 48 10,                     -- 8..9
   .moveLeft .input, .branch .input 12 10 10,                     -- 10..11
   -- Search left past spent tokens. A blank ends the run.
   .moveLeft .input, .branch .input 48 12 14,                     -- 12..13
   .write .input false, .moveRight .input, .branch .input 17 15 15, -- 14..16
   -- A one-bit valid modulus has a unique residue.
   .moveRight .input, .moveRight .input, .branch .input 22 20 20, -- 17..19
   .moveLeft .input, .jump 24, .write .output false, .halt,       -- 20..23
   -- Compare the freshly sampled bits in little-endian order.
   .branch .input 49 25 25, .randomBit .output, .branch .input 48 27 28,
   .branch .output 48 39 45, .branch .output 48 42 39,            -- 24..28 equal
   .branch .input 48 30 30, .randomBit .output, .branch .input 48 32 33,
   .branch .output 48 42 45, .branch .output 48 42 42,            -- 29..33 less
   .branch .input 49 35 35, .randomBit .output, .branch .input 48 37 38,
   .branch .output 48 45 45, .branch .output 48 42 45,            -- 34..38 greater
   .moveRight .input, .moveRight .output, .jump 24,               -- 39..41
   .moveRight .input, .moveRight .output, .jump 29,               -- 42..44
   .moveRight .input, .moveRight .output, .jump 34,               -- 45..47
   .halt,                                                        -- 48
   -- On rejection erase each candidate cell before retrying.
   .moveLeft .input, .branch .input 12 51 51,                     -- 49..50
   .moveLeft .output, .erase .output, .jump 49]                   -- 51..53

theorem program_length : program.length = 54 := rfl

/-- A proof checker for deterministic code fragments. Encountering a
random instruction, or attempting another step past halt, fails the check. -/
def trace : Nat → Configuration → Option Configuration
  | 0, c => some c
  | n + 1, c => match next program c with
    | some (.inl d) => trace n d
    | _ => none

theorem checked {n : Nat} {c d : Configuration} (h : trace n c = some d) :
    evalConfigWithin program c n = PMF.pure d := by
  induction n generalizing c with
  | zero =>
    have := Option.some.inj h
    subst d
    rfl
  | succ n ih =>
    cases he : next program c with
    | none => simp [trace, he] at h
    | some t =>
      cases t with
      | inr _ => simp [trace, he] at h
      | inl m =>
        have hm : trace n m = some d := by simpa only [trace, he] using h
        rw [evalConfigWithin_succ_head, show stepPMF program c = PMF.pure m by simp [stepPMF, he],
          PMF.pure_bind]
        exact ih hm

noncomputable def run (c : Configuration) (n : Nat) : PMF (Option (List Bool)) :=
  (evalConfigWithin program c n).map Configuration.output?

theorem run_add (c : Configuration) (n k : Nat) :
    run c (n + k) = (evalConfigWithin program c n).bind (fun d => run d k) := by
  simp only [run, evalConfigWithin_add, PMF.map_bind]

theorem run_halted (c : Configuration) (h : c.halted = true) (n : Nat) :
    run c n = PMF.pure (some c.outputBits) := by
  induction n with
  | zero => simp [run, evalConfigWithin, PMF.pure_map, Configuration.output?, h]
  | succ n ih =>
    unfold run at ih ⊢
    rw [evalConfigWithin_succ_head, show stepPMF program c = PMF.pure c by simp [stepPMF, next, h],
      PMF.pure_bind, ih]

theorem run_trace {n : Nat} {c d : Configuration} (h : trace n c = some d) (k : Nat) :
    run c (n + k) = run d k := by rw [run_add, checked h, PMF.pure_bind]

def tokens (n : Nat) := List.replicate n (some true)
def marks (n : Nat) := List.replicate n (some false)
def blanks (n : Nat) : Tape := { right := List.replicate n none }
def suffix (bits : List Bool) := bits.map some ++ [none]

/-- The separator lies under the input head. The two sides of the counter
hold spent and available tokens. All output cells are blank. -/
def counter (spent remaining : Nat) (bits : List Bool) (old : Nat) : Configuration :=
  { pc := 12
    inputTape := { left := marks spent ++ tokens remaining, right := suffix bits }
    outputTape := blanks old }

def header (spent : Nat) (bits : List Bool) : Configuration :=
  { inputTape := { Tape.ofBits bits with left := tokens spent } }

def validate (before : List (Option Bool)) (bits : List Bool) : Configuration :=
  { pc := 5, inputTape := { Tape.ofBits bits with left := before } }

theorem read_prefix (spent remaining : Nat) (bits : List Bool) :
    evalConfigWithin program (header spent (List.replicate remaining true ++ bits))
      (3 * remaining) = PMF.pure (header (spent + remaining) bits) := by
  induction remaining generalizing spent with
  | zero => simp [evalConfigWithin]
  | succ n ih =>
    have h : trace 3 (header spent (true :: (List.replicate n true ++ bits))) =
        some (header (spent + 1) (List.replicate n true ++ bits)) := by
      cases List.replicate n true ++ bits <;> rfl
    rw [List.replicate_succ, List.cons_append, show 3 * (n + 1) = 3 + 3 * n by omega,
      evalConfigWithin_add, checked h, PMF.pure_bind, ih]
    rw [show spent + 1 + n = spent + (n + 1) by omega]

theorem initial_header (bits : List Bool) :
    Configuration.initial bits = header 0 bits := by cases bits <;> rfl

theorem prepare (r : Nat) (bits : List Bool) :
    evalConfigWithin program (Configuration.initial (input r bits)) (3 * r + 3) =
      PMF.pure (validate (none :: tokens r) bits) := by
  have h : trace 3 (header r (false :: bits)) = some (validate (none :: tokens r) bits) := by
    cases bits <;> rfl
  rw [initial_header]
  change evalConfigWithin program (header 0 (List.replicate r true ++ false :: bits)) _ = _
  rw [evalConfigWithin_add, read_prefix, Nat.zero_add, PMF.pure_bind, checked h]

theorem validation_scan (before : List (Option Bool)) (bits : List Bool) :
    evalConfigWithin program (validate before bits) (3 * bits.length) =
      PMF.pure (validate (bits.reverse.map some ++ before) []) := by
  induction bits generalizing before with
  | nil => simp [evalConfigWithin]
  | cons b t ih =>
    have h : trace 3 (validate before (b :: t)) = some (validate (some b :: before) t) := by
      cases b <;> cases t <;> rfl
    rw [show 3 * (b::t).length = 3 + 3 * t.length by simp; omega, evalConfigWithin_add,
      checked h, PMF.pure_bind, ih]
    simp [List.reverse_cons]

def rewindCheck (r : Nat) (left : List Bool) (b : Bool) (right : List (Option Bool)) :
    Configuration :=
  { pc := 10, inputTape :=
    { left := left.map some ++ none :: tokens r, current := some b, right := right } }

theorem rewind_valid (r : Nat) (left : List Bool) (b : Bool) (right : List (Option Bool)) :
    evalConfigWithin program (rewindCheck r left b right) (2 * left.length + 2) =
      PMF.pure ({ pc := 12, inputTape :=
        { left := tokens r, right := left.reverse.map some ++ some b :: right } } :
          Configuration) := by
  induction left generalizing b right with
  | nil => apply checked; rfl
  | cons c rest ih =>
    have h : trace 2 (rewindCheck r (c::rest) b right) =
        some (rewindCheck r rest c (some b::right)) := by cases c <;> rfl
    rw [show 2 * (c::rest).length + 2 = 2 + (2 * rest.length + 2) by simp; omega,
      evalConfigWithin_add, checked h, PMF.pure_bind, ih]
    simp [List.reverse_cons]

theorem prepare_valid (r : Nat) (leading : List Bool) :
    let bits := leading ++ [true]
    evalConfigWithin program (Configuration.initial (input r bits))
      (3 * r + 5 * bits.length + 6) = PMF.pure (counter 0 r bits 0) := by
  dsimp only
  have h : trace 3 (validate ((leading ++ [true]).reverse.map some ++ none::tokens r) []) =
      some (rewindCheck r leading.reverse true [none]) := by
    simp only [List.reverse_append, List.reverse_singleton, List.map_cons,
      List.cons_append]
    rfl
  rw [show 3 * r + 5 * (leading ++ [true]).length + 6 =
      (3 * r + 3) + (3 * (leading ++ [true]).length +
        (3 + (2 * leading.reverse.length + 2))) by simp; omega,
    evalConfigWithin_add, prepare, PMF.pure_bind, evalConfigWithin_add, validation_scan,
    PMF.pure_bind, evalConfigWithin_add, checked h, PMF.pure_bind, rewind_valid]
  simp [counter, marks, blanks, suffix]

theorem missing_separator (r k : Nat) :
    evalWithin program (List.replicate r true) (3 * r + 2 + k) = PMF.pure (some []) := by
  have h : trace 2 (header r []) = some ({ pc := 48, halted := true, inputTape :=
      { left := tokens r } } : Configuration) := by rfl
  change run (Configuration.initial _) _ = _
  rw [initial_header, Nat.add_assoc, run_add]
  have hp := read_prefix 0 r []
  rw [List.append_nil, Nat.zero_add] at hp
  rw [hp, PMF.pure_bind, run_trace h, run_halted _ rfl]
  rfl

theorem invalid_modulus (r : Nat) (bits : List Bool)
    (invalid : bits = [] ∨ ∃ leading, bits = leading ++ [false]) (k : Nat) :
    evalWithin program (input r bits) (3 * r + 3 + 3 * bits.length + 4 + k) =
      PMF.pure (some []) := by
  have h : ∃ d, trace 4 (validate (bits.reverse.map some ++ none::tokens r) []) = some d ∧
      d.halted = true ∧ d.outputBits = [] := by
    rcases invalid with rfl | ⟨leading, rfl⟩
    · exact ⟨{ pc := 48, halted := true, inputTape := { left := tokens r, right := [none] } },
        rfl, rfl, rfl⟩
    · simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.map_cons]
      exact ⟨{ pc := 48, halted := true, inputTape :=
        { left := leading.reverse.map some ++ none::tokens r, current := some false, right :=
            [none] } }, rfl, rfl, rfl⟩
  obtain ⟨d, hd, hh, ho⟩ := h
  change run (Configuration.initial _) _ = _
  rw [Nat.add_assoc _ 4, Nat.add_assoc _ (3 * bits.length), run_add, prepare, PMF.pure_bind,
    run_add, validation_scan, PMF.pure_bind, run_trace hd, run_halted _ hh, ho]

end Machine.BoundedRejectionSampling
