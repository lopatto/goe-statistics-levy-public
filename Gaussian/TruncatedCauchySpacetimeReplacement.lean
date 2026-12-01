module

public import Gaussian.TruncatedCauchySmoothingCollapse
public import Gaussian.TruncatedCauchyTimeContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Replacing the space and time arguments of the cutoff heat density. -/

@[expose] public section

noncomputable section

open scoped NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the separate space and time bounds also
control simultaneous replacement of a heat-kernel time and spatial argument. -/
theorem abs_sub_truncatedCauchyLebesgueDensity_le_spacetime {s t density cutoff : ℝ≥0}
    (hs : 0 < s) (hDensity : 0 < density) (hst : s ≤ t) (htCutoff : t ≤ cutoff) (x y : ℝ) :
    let γ := Real.pi*(density : ℝ)*(s : ℝ)
    let u := 2*(s : ℝ)*(density : ℝ)/(cutoff : ℝ)
    let B := 3*Real.exp (u*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)
    |truncatedCauchyLebesgueDensity t density cutoff x -
      truncatedCauchyLebesgueDensity s density cutoff y| ≤
      truncatedCauchyTimeDerivativeConstant density*((t : ℝ)-(s : ℝ))/(x^2+γ^2) +
        2*B*min (|x-y|/γ) 1 := by
  have hCutoff : 0 < cutoff := hs.trans_le (hst.trans htCutoff)
  let p := truncatedCauchyLebesgueDensity t density cutoff
  let q := truncatedCauchyLebesgueDensity s density cutoff
  have hEq : p x-q y = (p x-q x)+(q x-q y) := by ring
  change |p x-q y| ≤ _
  rw [hEq]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_sub_truncatedCauchyLebesgueDensity_le_time hs hDensity hst htCutoff x)
    (abs_sub_truncatedCauchyLebesgueDensity_le_min hs hDensity hCutoff x y))

/-- `universalityperturbation2`: the uniform space-time replacement bound for
LSY v4 (3.164), using the smaller time in the reciprocal quadratic factor. -/
theorem abs_sub_truncatedCauchyLebesgueDensity_le_uniform_spacetime {s t density cutoff : ℝ≥0}
    (hs : 0 < s) (hDensity : 0 < density) (hst : s ≤ t) (htCutoff : t ≤ cutoff) (x y : ℝ) :
    let a := Real.pi*(density : ℝ)
    let C := truncatedCauchyTimeDerivativeConstant density +
      6*Real.exp (2*(density : ℝ)*(Real.pi+1))*Real.pi⁻¹
    |truncatedCauchyLebesgueDensity t density cutoff x -
      truncatedCauchyLebesgueDensity s density cutoff y| ≤
      (C/a^2)*(((t : ℝ)-(s : ℝ))+|x-y|)/(s : ℝ)^2 := by
  let a := Real.pi*(density : ℝ)
  let γ := a*(s : ℝ)
  let u := 2*(s : ℝ)*(density : ℝ)/(cutoff : ℝ)
  let B := 3*Real.exp (u*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)
  let Ct := truncatedCauchyTimeDerivativeConstant density
  let Cx := 6*Real.exp (2*(density : ℝ)*(Real.pi+1))*Real.pi⁻¹
  let Δ := (t : ℝ)-(s : ℝ)
  have hDelta : 0 ≤ Δ := sub_nonneg.mpr hst
  have ha : 0 < a := by dsimp only [a]; positivity
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hCt : 0 ≤ Ct := truncatedCauchyTimeDerivativeConstant_nonneg density
  have hCx : 0 ≤ Cx := by dsimp only [Cx]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hCutoff : 0 < (cutoff : ℝ) := hs.trans_le (hst.trans htCutoff)
  have hSmall : (s : ℝ) ≤ (cutoff : ℝ) := hst.trans htCutoff
  have hu : u ≤ 2*(density : ℝ) := calc
    _ = (2*(density : ℝ))*((s : ℝ)/(cutoff : ℝ)) := by dsimp only [u]; ring
    _ ≤ (2*(density : ℝ))*1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hCutoff).mpr hSmall) (by positivity)
    _ = _ := mul_one _
  have hSpace : 2*B*min (|x-y|/γ) 1 ≤ Cx*|x-y|/γ^2 := calc
    _ ≤ 2*B*(|x-y|/γ) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = 6*Real.exp (u*(Real.pi+1))*Real.pi⁻¹*|x-y|/γ^2 := by
      dsimp only [B]
      field_simp [hγ.ne']
      ring
    _ ≤ _ := by dsimp only [Cx]; gcongr
  have hTime : Ct*Δ/(x^2+γ^2) ≤ Ct*Δ/γ^2 :=
    div_le_div_of_nonneg_left (mul_nonneg hCt hDelta) (sq_pos_of_pos hγ)
      (le_add_of_nonneg_left (sq_nonneg x))
  have h := abs_sub_truncatedCauchyLebesgueDensity_le_spacetime hs hDensity hst htCutoff x y
  change _ ≤ ((Ct+Cx)/a^2)*(Δ+|x-y|)/(s : ℝ)^2
  calc
    _ ≤ Ct*Δ/(x^2+γ^2)+2*B*min (|x-y|/γ) 1 := h
    _ ≤ Ct*Δ/γ^2+Cx*|x-y|/γ^2 := add_le_add hTime hSpace
    _ = (Ct*Δ+Cx*|x-y|)/γ^2 := by rw [add_div]
    _ ≤ (Ct+Cx)*(Δ+|x-y|)/γ^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg γ)
      nlinarith only [mul_nonneg hCt (abs_nonneg (x-y)), mul_nonneg hCx hDelta]
    _ = _ := by dsimp only [γ]; rw [mul_pow]; ring

/-- A logarithmic scale ratio bounded by a power of `N` can be absorbed into
any positive power of `N`, with an explicit constant. -/
theorem two_add_log_ratio_le_rpow {N s t D ε : ℝ} (hN : 1 ≤ N) (hs : 0 < s) (hst : s ≤ t)
    (hD : 0 ≤ D) (hε : 0 < ε) (hRatio : t/s ≤ N^D) :
    2+Real.log (t/s) ≤ (2+D/ε)*N^ε := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have h1 : 1 ≤ N^ε := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN hε.le
  have hLogRatio := Real.log_le_log (div_pos (hs.trans_le hst) hs) hRatio
  rw [Real.log_rpow hN'] at hLogRatio
  have hL := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN' ε)
  rw [Real.log_rpow hN'] at hL
  have hLogN : Real.log N ≤ N^ε/ε := by
    apply (le_div_iff₀ hε).mpr
    linarith only [hL]
  calc
    _ ≤ 2+D*Real.log N := add_le_add_right hLogRatio _
    _ ≤ 2+D*(N^ε/ε) := add_le_add_right (mul_le_mul_of_nonneg_left hLogN hD) _
    _ ≤ 2*N^ε+D*(N^ε/ε) := add_le_add_left (by linarith only [h1]) _
    _ = _ := by ring

end LevyProbe
