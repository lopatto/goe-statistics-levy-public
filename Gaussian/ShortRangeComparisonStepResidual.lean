module

public import Gaussian.ShortRangeComparisonSquareError
public import Gaussian.ShortRangeWeightedGridMoments
public import Gaussian.TimeSpaceItoTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar comparison-energy mesh error is bounded by the integrable budget. -/

@[expose] public section

set_option autoImplicit false

namespace LevyProbe

/-- The comparison-energy error uses the same six residuals as the
weighted mesh convergence theorem. The spatial displacement is exactly
the scaled Brownian increment plus the integrated particle drift. -/
theorem shortRangeComparisonEnergyStepError_le
    {v V u U ft g gg d r noise σ A h M : ℝ} (hM : 1 ≤ M) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hV : |V| ≤ M*h) (hA : |A| ≤ M*h) (hv : |v| ≤ M) (hg : |g| ≤ M) (hgg : |gg| ≤ M)
    (hValue : |U-u| ≤ M*(h+ |σ*noise+A|))
    (hLinear : |U-u-g*(σ*noise+A)| ≤ M*(h+(σ*noise+A)^2))
    (hTaylor : |U-u-ft*h-g*(σ*noise+A)-gg*(σ*noise+A)^2/2| ≤
      M*(h^2+h*|σ*noise+A| + |σ*noise+A|^3)) :
    let drift := ft+g*r+gg*σ^2/2
    let gaussian := g*σ*noise+(gg*σ^2/2)*(noise^2-h)
    2*|v| * (|V-d*h| + |U-u-drift*h-gaussian|)+
      |V-(U-u)+g*σ*noise| * |V-(U-u)-g*σ*noise| ≤
      (2*M^2+2*(2*M+M^2)^2)*shortRangeWeightedStepResidual h V d (σ*noise) A r := by
  intro drift gaussian
  let z := σ*noise+A
  let T := h^2+h*|z| + |z|^3
  let R := shortRangeWeightedStepResidual h V d (σ*noise) A r
  let K := 2*M+M^2
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hS : |U-u-drift*h-gaussian| ≤ M*(T+ |A-r*h| + |z^2-(σ*noise)^2|) := by
    have H := abs_time_space_itoStepRemainder_le u U 0 z ft g gg r noise σ h
    simp only [sub_zero, show z-σ*noise-r*h = A-r*h by dsimp only [z]; ring] at H
    have hHalf : |gg|/2 ≤ M := by linarith only [hgg,abs_nonneg gg]
    exact H.trans ((add_le_add (add_le_add hTaylor
      (mul_le_mul_of_nonneg_right hg (abs_nonneg _)))
      (mul_le_mul_of_nonneg_right hHalf (abs_nonneg _))).trans_eq (by ring))
  have hSmall : |V-d*h| + |U-u-drift*h-gaussian| ≤ M*R := by
    have hAmp : |V-d*h| ≤ M*|V-d*h| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (abs_nonneg (V-d*h))
    exact (add_le_add hAmp hS).trans_eq (by unfold R shortRangeWeightedStepResidual T; ring)
  have hSquare : |V-(U-u)+g*σ*noise| * |V-(U-u)-g*σ*noise| ≤ 2*K^2*R := by
    have hDiff : |z-σ*noise| ≤ M*h := by simpa only [z,add_sub_cancel_left] using hA
    have H := abs_shortRangeComparisonSquareError_le hM₀ hh hh₁ hV hDiff hg hValue hLinear
    simp only [← mul_assoc g σ noise] at H
    refine H.trans ?_
    calc
      _ = K^2*(h^2+2*h*|z| + 2*|z|^3) := rfl
      _ ≤ K^2*(2*R) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
        unfold R shortRangeWeightedStepResidual
        change h^2+2*h*|z| + 2*|z|^3 ≤ 2*(|V-d*h| + h^2+ |z|^3+h*|z| + |A-r*h| + |z^2-(σ*noise)^2|)
        linarith only [sq_nonneg h,abs_nonneg (V-d*h),abs_nonneg (A-r*h),abs_nonneg (z^2-(σ*noise)^2)]
      _ = _ := by ring
  have hTwo : 2*|v| ≤ 2*M := by linarith only [hv]
  calc
    _ ≤ (2*M)*(M*R)+2*K^2*R := add_le_add
      (mul_le_mul hTwo hSmall (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)) hSquare
    _ = _ := by dsimp only [K]; ring

end LevyProbe
