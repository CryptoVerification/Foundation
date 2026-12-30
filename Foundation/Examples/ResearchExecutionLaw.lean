module

public import Foundation.Examples.ResearchFullExecution

/-!
# A composable block retaining the joint law of the final state and charge

The retained-key witness is reconstructed logically from the actual frame.
No second sampling of the key takes place.
-/

@[expose] public section

namespace Foundation.Examples.ResearchFullExecution
open Foundation.Symmetric.RandomFunctionMAC
open Foundation.Probability TimedExecution
open CompactRound (Retained)
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
noncomputable section

def start : Control := dispatch domain empty.saved

def generated (mask : List Bool) : PMF Control := TimedExecution.eval (step mask) (setup domain) start

def savedKey (mask : List Bool) (mid : Control) : Retained Unit := by
  classical
  exact if h : mid ∈ (generated mask).support then
    Classical.choose (initialized mask domain empty (by decide) (by decide)
      (fun _ _ => by simp [empty]) mid h) else empty

theorem saved_spec (mask : List Bool) (mid : Control) (hm : mid ∈ (generated mask).support) :
    mid = dispatch [] (savedKey mask mid).saved ∧ (savedKey mask mid).table.length = 8 := by
  unfold savedKey
  rw [dif_pos hm]
  have spec := Classical.choose_spec (initialized mask domain empty (by decide) (by decide)
    (fun _ _ => by simp [empty]) mid hm)
  exact ⟨spec.1, by simpa [domain, empty] using congrArg List.length spec.2⟩

def charges (mask : List Bool) : PMF (Control × Nat) :=
  (generated mask).bind fun mid =>
    ((ConfiguredExecution.whole mask silent silent (savedKey mask mid) () []).costed ()).map
      (fun out => (.serving (ConfiguredExecution.embed out.1), setup domain + out.2))

theorem charged_return (mask : List Bool) (r : Control × Nat) (h : r ∈ (charges mask).support) :
    r.2 ≤ budget mask ∧ step mask r.1 = PMF.pure r.1 ∧
      r.1 ∈ (TimedExecution.eval (step mask) r.2 start).support := by
  rw [charges, PMF.mem_support_bind_iff] at h
  obtain ⟨mid, hm, h⟩ := h
  rw [PMF.mem_support_map_iff] at h
  obtain ⟨⟨out, ticks⟩, ht, rfl⟩ := h
  obtain ⟨eq, len⟩ := saved_spec mask mid hm
  obtain ⟨reach, bound, post⟩ :=
    ConfiguredExecution.whole_costed mask silent silent (savedKey mask mid) () [] (out, ticks) ht
  rw [len] at bound
  refine ⟨Nat.add_le_add_left bound _, ?_, ?_⟩
  · rw [step, ConfiguredExecution.stopped_absorbing mask silent silent (savedKey mask mid) ()
      [] out post, PMF.pure_map]
  · rw [TimedExecution.eval_add, PMF.mem_support_bind_iff]
    refine ⟨mid, hm, ?_⟩
    have he := congrArg (TimedExecution.eval (step mask) ticks) eq
    rw [he, dispatch, serve_run, PMF.mem_support_map_iff]
    exact ⟨_, reach, rfl⟩

/-- The lower and upper estimates concern the same run distribution. -/
theorem charged_range (mask : List Bool) (r : Control × Nat) (hr : r ∈ (charges mask).support) :
    9764 ≤ r.2 ∧ r.2 ≤ 16512 + 3 * mask.length := by
  have upper := (charged_return mask r hr).1
  rw [charges, PMF.mem_support_bind_iff] at hr
  obtain ⟨mid, _, hm⟩ := hr
  rw [PMF.mem_support_map_iff] at hm
  obtain ⟨⟨out, ticks⟩, ht, rfl⟩ := hm
  have low := four_services mask (savedKey mask mid) out ticks ht
  change setup domain + ticks ≤ setup domain + (584 * 8 + 2096 + 3 * mask.length) at upper
  rw [concrete.1] at upper
  change 9764 ≤ 9744 + ticks ∧ 9744 + ticks ≤ 16512 + 3 * mask.length
  omega

def fullBlock (mask : List Bool) : Block (step mask) start where
  budget := budget mask
  outcome := charges mask
  bounded := fun r h => (charged_return mask r h).1
  law := by
    intro horizon enough
    unfold budget at enough
    have split : horizon = setup domain + (horizon - setup domain) := by omega
    conv_lhs => rw [split, TimedExecution.eval_add]
    rw [charges, PMF.bind_bind]
    apply Foundation.Probability.bind_congr_of_support
    intro mid hm
    obtain ⟨eq, len⟩ := saved_spec mask mid hm
    have he := congrArg (TimedExecution.eval (step mask) (horizon - setup domain)) eq
    rw [he, dispatch, serve_run, PMF.bind_map]
    let proc := ConfiguredExecution.whole mask silent silent (savedKey mask mid) () []
    have law := proc.law () (horizon - setup domain)
      (by unfold proc; rw [ConfiguredExecution.whole_budget, len]; omega)
    change (TimedExecution.eval _ _ (proc.entry ())).map _ = _
    rw [law, PMF.map_bind]
    apply congrArg (PMF.bind (proc.costed ()))
    funext r
    change _ = TimedExecution.eval (step mask) (horizon - (setup domain + r.2)) (.serving (ConfiguredExecution.embed r.1))
    rw [← Nat.sub_sub, serve_run]
    rfl

theorem final_distribution (mask : List Bool) (h : Nat) (enough : budget mask ≤ h) :
    TimedExecution.eval (step mask) h start = (charges mask).map Prod.fst :=
  (fullBlock mask).final_law (fun r hr => (charged_return mask r hr).2.1) h enough

end
end Foundation.Examples.ResearchFullExecution
