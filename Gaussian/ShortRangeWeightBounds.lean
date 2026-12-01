module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-! Bounded derivatives of smooth weights with constant plateaus. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace LevyProbe

/-- Smooth functions constant at both ends have a global bound on each derivative,
including the zeroth derivative. Applied to the finite-speed cutoff, this permits
uniform Taylor bounds without an additional position cap. -/
theorem exists_bound_iteratedDeriv_of_twoPlateaus {g : ℝ → ℝ} (n : ℕ)
    (hg : ContDiff ℝ n g) {a b u v : ℝ}
    (hu : ∀ x ≤ a, g x = u) (hv : ∀ x ≥ b, g x = v) :
    ∃ C ≥ 0, ∀ x, |iteratedDeriv n g x| ≤ C := by
  have hc := hg.continuous_iteratedDeriv n le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K (|u|+|v|), le_trans (by positivity) (le_max_right ..), ?_⟩
  intro x
  rcases lt_or_ge x a with hxa | hax
  · have he : g =ᶠ[𝓝 x] fun _ => u := by
      filter_upwards [Iio_mem_nhds hxa] with y hy
      exact hu y (le_of_lt (show y < a from hy))
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    split
    · exact (le_add_of_nonneg_right (abs_nonneg v)).trans (le_max_right ..)
    · simpa only [abs_zero] using (add_nonneg (abs_nonneg u) (abs_nonneg v)).trans (le_max_right K _)
  rcases lt_or_ge b x with hbx | hxb
  · have he : g =ᶠ[𝓝 x] fun _ => v := by
      filter_upwards [Ioi_mem_nhds hbx] with y hy
      exact hv y (le_of_lt (show b < y from hy))
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    split
    · exact (le_add_of_nonneg_left (abs_nonneg u)).trans (le_max_right ..)
    · simpa only [abs_zero] using (add_nonneg (abs_nonneg u) (abs_nonneg v)).trans (le_max_right K _)
  · exact (by simpa only [Real.norm_eq_abs] using hK x ⟨hax,hxb⟩ : |iteratedDeriv n g x| ≤ K).trans
      (le_max_left ..)

/-- A uniform real bound on the derivative gives the difference estimate used in
the weight-amplitude cross term. -/
theorem abs_shortRange_weight_sub_le {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {C : ℝ} (hd : ∀ x, |deriv g x| ≤ C) (x y : ℝ) :
    |g x - g y| ≤ C * |x-y| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := g) (fun z _ => hg z) (fun z _ => by simpa only [Real.norm_eq_abs] using hd z)
    (show y ∈ (Set.univ : Set ℝ) from trivial) (show x ∈ (Set.univ : Set ℝ) from trivial)
  simpa only [Real.norm_eq_abs] using h

end LevyProbe
