module

public import Gaussian.ShortRangeItoGridStep
public import Gaussian.ShortRangeWeightBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform residual budget for one exponential weighted-energy step. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

/-- `universalityperturbation2`: under bounded amplitudes, drift and weight derivatives,
all errors in a scalar weighted Itô step are dominated by a common finite constant.
The six summands have separate vanishing estimates on the deterministic mesh. -/
theorem abs_shortRange_weightedItoGridStep_le_uniform {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) {M : ℝ} (hM : 1 ≤ M)
    (h₀ : ∀ x, |g x| ≤ M) (h₁ : ∀ x, |deriv g x| ≤ M)
    (h₂ : ∀ x, |deriv (deriv g) x| ≤ M) (h₃ : ∀ x, |iteratedDeriv 3 g x| ≤ M)
    (v w y z d r b σ Δ : ℝ) (hΔ : 0 ≤ Δ) (hv : |v| ≤ M) (hw : |w| ≤ M)
    (hAmp : |w-v| ≤ M*Δ) :
    let drift := 2*g y*v*d + v^2*(deriv g y*r + deriv (deriv g) y*σ^2/2)
    let noise := v^2*deriv g y*σ*b + (v^2*deriv (deriv g) y*σ^2/2)*(b^2-Δ)
    |g z*w^2 - g y*v^2 - drift*Δ - noise| ≤
      2*M^3 * (|w-v-d*Δ| + Δ^2 + |z-y|^3 + Δ* |z-y| +
        |z-y-σ*b-r*Δ| + |(z-y)^2-(σ*b)^2|) := by
  intro drift noise
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hvSq : v^2 ≤ M^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hStepSq : (w-v)^2 ≤ M^2*Δ^2 := by
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hAmp 2
  have hAmpTerm : |g y| * (2 * |v| * |w-v-d*Δ| + (w-v)^2) ≤
      2*M^2* |w-v-d*Δ| + M^3*Δ^2 := by
    have hProd : 2 * |v| * |w-v-d*Δ| ≤ 2*M* |w-v-d*Δ| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) (abs_nonneg _)
    calc
      _ ≤ M * (2* |v| * |w-v-d*Δ| + (w-v)^2) := mul_le_mul_of_nonneg_right (h₀ y) (by positivity)
      _ ≤ M * (2*M* |w-v-d*Δ| + M^2*Δ^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hProd hStepSq) hM₀
      _ = _ := by ring
  have hCubic : v^2*(M* |z-y|^3/6) ≤ M^3* |z-y|^3/6 := calc
    _ ≤ M^2*(M* |z-y|^3/6) := mul_le_mul_of_nonneg_right hvSq (by positivity)
    _ = _ := by ring
  have hCross : |w-v| * |w+v| * |g z-g y| ≤ 2*M^3*Δ* |z-y| := by
    have hPair := (abs_add_le w v).trans (add_le_add hw hv)
    have hLipschitz := abs_shortRange_weight_sub_le (hg.differentiable (by norm_num)) h₁ z y
    calc
      _ ≤ (M*Δ)*(M+M)*(M* |z-y|) :=
        mul_le_mul (mul_le_mul hAmp hPair (abs_nonneg _) (by positivity)) hLipschitz
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hPosErr : v^2*(M* |z-y-σ*b-r*Δ| + (M/2)* |(z-y)^2-(σ*b)^2|) ≤
      M^3* |z-y-σ*b-r*Δ| + (M^3/2)* |(z-y)^2-(σ*b)^2| := calc
    _ ≤ M^2*(M* |z-y-σ*b-r*Δ| + (M/2)* |(z-y)^2-(σ*b)^2|) :=
      mul_le_mul_of_nonneg_right hvSq (by positivity)
    _ = _ := by ring
  refine (abs_shortRange_weightedItoGridStep_le hg h₃ v w y z d r b σ Δ (h₁ y) (h₂ y)).trans ?_
  refine (add_le_add (add_le_add (add_le_add hAmpTerm hCubic) hCross) hPosErr).trans ?_
  have hSqCub : M^2 ≤ M^3 := calc
    M^2 = M^2 * 1 := (mul_one _).symm
    _ ≤ M^2 * M := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ = M^3 := by ring
  have hCoef₁ : 2*M^2 ≤ 2*M^3 := mul_le_mul_of_nonneg_left hSqCub (by norm_num)
  have hCoef₂ : M^3 ≤ 2*M^3 := by nlinarith only [show 0 ≤ M^3 by positivity]
  have hCoef₃ : M^3/6 ≤ 2*M^3 := by linarith only [show 0 ≤ M^3 by positivity]
  have hCoef₄ : M^3/2 ≤ 2*M^3 := by linarith only [show 0 ≤ M^3 by positivity]
  calc
    _ ≤ (2*M^3* |w-v-d*Δ| + 2*M^3*Δ^2) + 2*M^3* |z-y|^3 +
        2*M^3*Δ* |z-y| + (2*M^3* |z-y-σ*b-r*Δ| + 2*M^3* |(z-y)^2-(σ*b)^2|) := by
      have hT := mul_le_mul_of_nonneg_right hCoef₃ (show 0 ≤ |z-y|^3 by positivity)
      have hT' : M^3* |z-y|^3/6 ≤ 2*M^3* |z-y|^3 := by linarith only [hT]
      exact add_le_add (add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hCoef₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hCoef₂ (sq_nonneg _))) hT') le_rfl)
        (add_le_add (mul_le_mul_of_nonneg_right hCoef₂ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hCoef₄ (abs_nonneg _)))
    _ = _ := by ring

end LevyProbe
