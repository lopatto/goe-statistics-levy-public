module

public import Gaussian.TruncatedCauchyScaling
public import Gaussian.ShiftSmoothCutoff
public import Gaussian.ShiftMesoscopicProfile
public import Gaussian.DysonPaddedCenteredTrace

/-! The padded and native heat profiles give the same initial shift on retained ranks. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators

namespace LevyProbe

/-- Dilation of all physical scales preserves the primitive's value after
composing its spatial cutoff with the same dilation. -/
theorem cutoffShiftPrimitive_truncatedCauchyDensity_mul_space_time_cutoff
    {a time density cutoff : ℝ≥0} (ha : 0 < a) (ht : 0 < time) (hρ : 0 < density)
    (hc : 0 < cutoff) (χ : ℝ → ℝ) (x : ℝ) :
    cutoffShiftPrimitive χ (truncatedCauchyLebesgueDensity (a*time) density (a*cutoff)) ((a:ℝ)*x) =
      cutoffShiftPrimitive (fun y => χ ((a:ℝ)*y)) (truncatedCauchyLebesgueDensity time density cutoff) x := by
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let p' := truncatedCauchyLebesgueDensity (a*time) density (a*cutoff)
  let f (y : ℝ) := χ y*p' y
  have ha' : 0 < (a:ℝ) := ha
  have hScale := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=x) f (a:ℝ)
  rw [mul_zero,smul_eq_mul] at hScale
  change (∫ y in 0..((a:ℝ)*x), f y) = ∫ y in 0..x, χ ((a:ℝ)*y)*p y
  rw [← hScale,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  change (a:ℝ)*(χ ((a:ℝ)*y)*p' ((a:ℝ)*y)) = χ ((a:ℝ)*y)*p y
  rw [show p' ((a:ℝ)*y) = (a:ℝ)⁻¹*p y from
    truncatedCauchyLebesgueDensity_mul_space_time_cutoff ha ht hρ hc y]
  calc
    _ = ((a:ℝ)*(a:ℝ)⁻¹)*(χ ((a:ℝ)*y)*p y) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha'.ne',one_mul]

/-- The smooth spatial cutoff changes only its radius under positive dilation. -/
theorem scaledShiftCutoff_mul_radius_apply {a : ℝ} (ha : 0 < a) (R x : ℝ) :
    scaledShiftCutoff (a*R) (a*x) = scaledShiftCutoff R x := by
  unfold scaledShiftCutoff
  rw [mul_div_mul_left _ _ ha.ne']

/-- Dilation of time, jump cutoff, and spatial cutoff radius leaves the
value of the primitive unchanged at the corresponding physical points. -/
theorem cutoffShiftPrimitive_truncatedCauchyDensity_mul_all_scales
    {a time density cutoff : ℝ≥0} (ha : 0 < a) (ht : 0 < time) (hρ : 0 < density)
    (hc : 0 < cutoff) (R x : ℝ) :
    cutoffShiftPrimitive (scaledShiftCutoff ((a:ℝ)*R))
      (truncatedCauchyLebesgueDensity (a*time) density (a*cutoff)) ((a:ℝ)*x) =
    cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time density cutoff) x := by
  rw [cutoffShiftPrimitive_truncatedCauchyDensity_mul_space_time_cutoff ha ht hρ hc]
  have h : (fun y => scaledShiftCutoff ((a:ℝ)*R) ((a:ℝ)*y)) = scaledShiftCutoff R :=
    funext (scaledShiftCutoff_mul_radius_apply (show 0 < (a:ℝ) from ha) R)
  rw [h]

/-- On any original set of labels, the padded cutoff statistic relative to
its padded classical comparison array is exactly the native statistic.
This is an identity of deterministic arrays before expectation. -/
theorem lsy_padded_cutoffShiftPrimitive_statistic_eq_native {n : ℕ}
    (center : Fin (n+1)) (outer gap E R : ℝ) (x γ : Fin (n+1) → ℝ)
    (sites : Finset (Fin (n+1))) {time density cutoff : ℝ≥0}
    (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) :
    let a := dysonPaddedEnergyScale n
    let aNN : ℝ≥0 := ⟨a,(dysonPaddedEnergyScale_pos n).le⟩
    let F := cutoffShiftPrimitive (scaledShiftCutoff (a*R))
      (truncatedCauchyLebesgueDensity (aNN*time) density (aNN*cutoff))
    let f := cutoffShiftPrimitive (scaledShiftCutoff R) (truncatedCauchyLebesgueDensity time density cutoff)
    (∑ j ∈ sites.map (dysonPaddedRank center).toEmbedding,
      (F (dysonPaddedCenteredInput center outer gap E x j)-F (dysonPaddedCenteredInput center outer gap E γ j))) =
    ∑ j ∈ sites, (f (x j-E)-f (γ j-E)) := by
  intro a aNN F f
  have ha : 0 < aNN := dysonPaddedEnergyScale_pos n
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  change F (dysonPaddedCenteredInput center outer gap E x (dysonPaddedRank center j))-
    F (dysonPaddedCenteredInput center outer gap E γ (dysonPaddedRank center j)) = f (x j-E)-f (γ j-E)
  simp only [dysonPaddedCenteredInput,dysonPaddedStart_native]
  have h (y : ℝ) : F (a*y) = f y :=
    cutoffShiftPrimitive_truncatedCauchyDensity_mul_all_scales ha ht hρ hc R y
  rw [h,h]

end LevyProbe
