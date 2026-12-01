module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combining a near-diagonal peak and a far-entry inverse-square bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: the peak and far-entry estimates fit
the single Cauchy profile used in LSY v4 (3.81) and Theorem 4.7. -/
theorem le_shortRangeCauchyProfile_of_peak_far {value width distance ratio C₀ C₁ : ℝ}
    (hWidth : 0 < width) (hDistance : 0 ≤ distance) (hRatio : 1 ≤ ratio)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hPeak : value ≤ C₀ / width)
    (hFar : ratio * width < distance → value ≤ C₁ * width / distance^2) :
    value ≤ max (C₀ * (1 + ratio^2)) (2 * C₁) * width / (width^2 + distance^2) := by
  have hDenom : 0 < width^2 + distance^2 := by positivity
  have hMono : Monotone (fun C : ℝ => C * width / (width^2 + distance^2)) := fun _ _ h =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hWidth.le) hDenom.le
  by_cases hd : distance ≤ ratio * width
  · refine hPeak.trans (?_ : C₀ / width ≤ _)
    calc
      _ ≤ C₀ * (1 + ratio^2) * width / (width^2 + distance^2) := by
        have hSquare := (sq_le_sq₀ hDistance (by positivity : 0 ≤ ratio * width)).mpr hd
        have hBound := mul_le_mul_of_nonneg_left hSquare hC₀
        apply (div_le_div_iff₀ hWidth hDenom).mpr
        nlinarith only [hBound]
      _ ≤ _ := hMono (le_max_left _ _)
  · have hW : width ≤ distance := (le_mul_of_one_le_left hWidth.le hRatio).trans (lt_of_not_ge hd).le
    have hD : 0 < distance^2 := sq_pos_of_pos (hWidth.trans_le hW)
    refine (hFar (lt_of_not_ge hd)).trans ?_
    calc
      _ ≤ 2 * C₁ * width / (width^2 + distance^2) := by
        have hSquare := (sq_le_sq₀ hWidth.le hDistance).mpr hW
        have hBound := mul_le_mul_of_nonneg_left hSquare (mul_nonneg hC₁ hWidth.le)
        apply (div_le_div_iff₀ hD hDenom).mpr
        nlinarith only [hBound]
      _ ≤ _ := hMono (le_max_right _ _)

/-- The discrete time cutoff changes the peak denominator from the
elapsed time to its maximum with the microscopic unit. -/
theorem le_shortRangePeak_of_time_cutoff {value elapsed count C : ℝ}
    (hUnit : value ≤ 1) (hC : 1 ≤ C)
    (hPositiveTime : 1 ≤ count * elapsed → value ≤ C / (count * elapsed)) :
    value ≤ C / max 1 (count * elapsed) := by
  rcases le_total 1 (count * elapsed) with h | h
  · rw [max_eq_right h]
    exact hPositiveTime h
  · rw [max_eq_left h, div_one]
    exact hUnit.trans hC

end LevyProbe
