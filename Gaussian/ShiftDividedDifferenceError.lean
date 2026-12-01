module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Divided-difference error bounds valid both near and away from coinciding spectral parameters. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Differentiating the divided difference in its second variable produces
the exact first-order Taylor remainder divided by the squared displacement. -/
theorem deriv_dividedDifference_eq_taylorRemainder {f : ℂ → ℂ} {z z' : ℂ}
    (hf : DifferentiableAt ℂ f z') (hne : z ≠ z') :
    deriv (fun v => (f z-f v)/(z-v)) z' =
      (f z-f z'-(z-z')*deriv f z')/(z-z')^2 := by
  have hN := (hasDerivAt_const z' (f z)).sub hf.hasDerivAt
  have hD := (hasDerivAt_const z' z).sub (hasDerivAt_id z')
  have h := (hN.div hD (sub_ne_zero.mpr hne)).deriv
  change deriv (((fun _ => f z)-f)/((fun _ => z)-id)) z' = _
  rw [h]
  simp only [Pi.sub_apply,id,zero_sub]
  ring

/-- Close spectral parameters are controlled by the second derivative on
the closed displacement disk. The quotient introduces no small denominator. -/
theorem norm_deriv_dividedDifference_le_of_norm_secondDeriv_le
    {f : ℂ → ℂ} {z z' : ℂ} (hne : z ≠ z')
    (hf : ∀ v ∈ Metric.closedBall z' ‖z-z'‖, DifferentiableAt ℂ f v)
    (hdf : ∀ v ∈ Metric.closedBall z' ‖z-z'‖, DifferentiableAt ℂ (deriv f) v)
    {K : ℝ} (hK : ∀ v ∈ Metric.closedBall z' ‖z-z'‖, ‖deriv (deriv f) v‖ ≤ K) :
    ‖deriv (fun v => (f z-f v)/(z-v)) z'‖ ≤ K := by
  let d := ‖z-z'‖
  let s := Metric.closedBall z' d
  have hdd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hz' : z' ∈ s := Metric.mem_closedBall_self hdd.le
  have hz : z ∈ s := by simp only [s,Metric.mem_closedBall,dist_eq_norm,d,le_refl]
  have hC : Convex ℝ s := convex_closedBall _ _
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK z' hz')
  have hdfBound (v : ℂ) (hv : v ∈ s) : ‖fderiv ℂ (deriv f) v‖ ≤ K := by
    rw [← norm_deriv_eq_norm_fderiv]
    exact hK v hv
  have hVariation (v : ℂ) (hv : v ∈ s) : ‖deriv f v-deriv f z'‖ ≤ K*d := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le hdf hdfBound hC hz' hv
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hv) hK₀)
  let F (v : ℂ) := f v-(v-z')*deriv f z'
  have hF (v : ℂ) (hv : v ∈ s) : HasDerivAt F (deriv f v-deriv f z') v := by
    change HasDerivAt (f-(fun y => (y-z')*deriv f z')) (deriv f v-deriv f z') v
    simpa only [id,one_mul] using
      (hf v hv).hasDerivAt.sub (((hasDerivAt_id v).sub_const z').mul_const (deriv f z'))
  have hFN (v : ℂ) (hv : v ∈ s) : ‖fderiv ℂ F v‖ ≤ K*d := by
    rw [← norm_deriv_eq_norm_fderiv,(hF v hv).deriv]
    exact hVariation v hv
  have hDiff := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (hF v hv).differentiableAt) hFN hC hz' hz
  have hB : ‖f z-f z'-(z-z')*deriv f z'‖ ≤ K*d^2 := by
    have hE : F z-F z' = f z-f z'-(z-z')*deriv f z' := by dsimp only [F]; ring
    rw [hE] at hDiff
    exact hDiff.trans_eq (by dsimp only [d]; ring)
  rw [deriv_dividedDifference_eq_taylorRemainder (hf z' hz') hne,norm_div,norm_pow]
  exact (div_le_iff₀ (sq_pos_of_pos hdd)).2 hB

end LevyProbe
