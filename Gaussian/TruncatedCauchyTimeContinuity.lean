module

public import Gaussian.TruncatedCauchyTimeProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Quantitative positive-time continuity for the truncated Cauchy kernel. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace LevyProbe

/-- The time derivative prefactor in the cutoff-time window. -/
def truncatedCauchyTimeDerivativeConstant (density : ℝ≥0) : ℝ :=
  (density : ℝ)/Real.pi *
    (36*Real.exp (2*(density : ℝ)*(Real.pi+1)) + (8*Real.pi+2)*Real.exp (2*(density : ℝ)))

theorem truncatedCauchyTimeDerivativeConstant_nonneg (density : ℝ≥0) :
    0 ≤ truncatedCauchyTimeDerivativeConstant density := by
  unfold truncatedCauchyTimeDerivativeConstant
  positivity

/-- `universalityperturbation2`: the time derivative of the cutoff kernel
has a reciprocal-quadratic profile with a prefactor depending only on density
throughout the cutoff-time window. -/
theorem abs_deriv_time_truncatedCauchyLebesgueDensity_le_of_le_cutoff
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density)
    (hTimeCutoff : time ≤ cutoff) (x : ℝ) :
    |deriv (fun t : ℝ => truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff x) time| ≤
      truncatedCauchyTimeDerivativeConstant density /
        (x^2 + (Real.pi*(density : ℝ)*(time : ℝ))^2) := by
  let γ := Real.pi * (density : ℝ) * (time : ℝ)
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  have hCutoff := hTime.trans_le hTimeCutoff
  have hCutoff' : 0 < (cutoff : ℝ) := hCutoff
  have hTimeCutoff' : (time : ℝ) ≤ (cutoff : ℝ) := hTimeCutoff
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hRate : u ≤ 2*(density : ℝ) := calc
    _ = (2*(density : ℝ))*((time : ℝ)/(cutoff : ℝ)) := by dsimp only [u]; ring
    _ ≤ (2*(density : ℝ))*1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hCutoff').mpr hTimeCutoff') (by positivity)
    _ = _ := mul_one _
  have h := abs_deriv_time_truncatedCauchyLebesgueDensity_le hTime hDensity hCutoff x
  change |deriv _ (time : ℝ)| ≤
    ((density : ℝ)/Real.pi) * (36*Real.exp (u*(Real.pi+1))+(8*Real.pi+2)*Real.exp u) /
      (x^2+(Real.toNNReal γ : ℝ)^2) at h
  rw [Real.coe_toNNReal _ hγ.le] at h
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold truncatedCauchyTimeDerivativeConstant
  gcongr

/-- `universalityperturbation2`: varying the cutoff kernel time changes its
value by a linear time increment times the reciprocal-quadratic profile at
the smaller positive time. -/
theorem abs_sub_truncatedCauchyLebesgueDensity_le_time {s t density cutoff : ℝ≥0}
    (hs : 0 < s) (hDensity : 0 < density) (hst : s ≤ t) (htCutoff : t ≤ cutoff) (x : ℝ) :
    |truncatedCauchyLebesgueDensity t density cutoff x -
      truncatedCauchyLebesgueDensity s density cutoff x| ≤
      truncatedCauchyTimeDerivativeConstant density * ((t : ℝ)-(s : ℝ)) /
        (x^2+(Real.pi*(density : ℝ)*(s : ℝ))^2) := by
  rcases hst.eq_or_lt with heq | hst
  · subst t
    simp
  have hs' : 0 < (s : ℝ) := hs
  have hst' : (s : ℝ) < (t : ℝ) := hst
  have htCutoff' : (t : ℝ) ≤ (cutoff : ℝ) := htCutoff
  have hCutoff : 0 < cutoff := hs.trans_le (hst.le.trans htCutoff)
  let f (r : ℝ) := truncatedCauchyLebesgueDensity (Real.toNNReal r) density cutoff x
  have hDiff (r : ℝ) (hr : (s : ℝ) ≤ r) : DifferentiableAt ℝ f r :=
    (hasDerivAt_truncatedCauchyLebesgueDensity (hs'.trans_le hr) hDensity hCutoff x).differentiableAt
  obtain ⟨r, hr, hSlope⟩ := exists_deriv_eq_slope f hst'
    (fun r hr => (hDiff r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (hDiff r hr.1.le).differentiableWithinAt)
  have hr' : 0 < r := hs'.trans hr.1
  have hR : 0 < Real.toNNReal r := Real.toNNReal_pos.mpr hr'
  have hR' : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal _ hr'.le
  have hRCutoff : Real.toNNReal r ≤ cutoff := by
    apply NNReal.coe_le_coe.mp
    rw [hR']
    exact hr.2.le.trans htCutoff'
  have hProfile := abs_deriv_time_truncatedCauchyLebesgueDensity_le_of_le_cutoff hR hDensity hRCutoff x
  change |deriv f (Real.toNNReal r : ℝ)| ≤ _ at hProfile
  rw [hR'] at hProfile
  have hDenom : x^2+(Real.pi*(density : ℝ)*(s : ℝ))^2 ≤ x^2+(Real.pi*(density : ℝ)*r)^2 := by
    have hSR : (s : ℝ) ≤ r := hr.1.le
    gcongr
  have hDeriv : |deriv f r| ≤ truncatedCauchyTimeDerivativeConstant density /
      (x^2+(Real.pi*(density : ℝ)*(s : ℝ))^2) :=
    hProfile.trans (div_le_div_of_nonneg_left (truncatedCauchyTimeDerivativeConstant_nonneg density)
      (by positivity) hDenom)
  have htVal : f t = truncatedCauchyLebesgueDensity t density cutoff x := by simp [f]
  have hsVal : f s = truncatedCauchyLebesgueDensity s density cutoff x := by simp [f]
  have hLength := sub_pos.mpr hst'
  have hSlopeAbs : |f t - f s| = |deriv f r| * ((t : ℝ)-(s : ℝ)) := by
    rw [hSlope, abs_div, abs_of_pos hLength, div_mul_cancel₀ _ hLength.ne']
  rw [← htVal, ← hsVal, hSlopeAbs]
  exact (mul_le_mul_of_nonneg_right hDeriv hLength.le).trans_eq (by ring)

end LevyProbe
