module

public import Gaussian.TruncatedCauchySpacetimeReplacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform profile-collapse coefficients on the actual long comparison clocks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- On the physical positive-density chart, the initial profile
collapse and the two clock variations have fixed coefficients times
the exact inverse time powers. -/
theorem shortRangeComparison_profile_clock_bounds
    {ρ ρlo ρhi time width : ℝ} (hLo : 0 < ρlo) (hLow : ρlo ≤ ρ) (hHigh : ρ ≤ ρhi)
    (hTime : 0 < time) (hWidth : 0 ≤ width) :
    let base := Real.pi*ρlo/4
    let γ := Real.pi*ρ*(time/4)
    let BF := 3*Real.exp (2*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)
    let space := 6*Real.exp (2*(Real.pi+1))/(Real.pi*γ^2)
    let clock := (ρ/Real.pi)*(36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/γ^2
    BF ≤ (3*Real.exp (2*(Real.pi+1))*(Real.pi⁻¹*base⁻¹))/time ∧
    width/γ ≤ base⁻¹*(width/time) ∧
    space ≤ (6*Real.exp (2*(Real.pi+1))/(Real.pi*base^2))/time^2 ∧
    clock ≤ ((ρhi/Real.pi)*(36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/base^2)/time^2 := by
  intro base γ BF space clock
  have hρ := hLo.trans_le hLow
  have hHi := hρ.le.trans hHigh
  have hBase : 0 < base := by unfold base; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hγLo : base*time ≤ γ := by
    unfold base γ
    calc
      _ = Real.pi*ρlo*(time/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLow Real.pi_pos.le) (by positivity)
  have hγInv : γ⁻¹ ≤ (base*time)⁻¹ := (inv_le_inv₀ hγ (mul_pos hBase hTime)).mpr hγLo
  have hγSq : (base*time)^2 ≤ γ^2 := pow_le_pow_left₀ (by positivity) hγLo 2
  refine ⟨?_,?_,?_,?_⟩
  · unfold BF
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγInv (by positivity : 0 ≤ Real.pi⁻¹))
      (by positivity)).trans_eq ?_
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · calc
      _ ≤ width/(base*time) := div_le_div_of_nonneg_left hWidth (mul_pos hBase hTime) hγLo
      _ = _ := by simp only [div_eq_mul_inv,mul_inv]; ring
  · unfold space
    have hDen := mul_le_mul_of_nonneg_left hγSq Real.pi_pos.le
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen).trans_eq ?_
    simp only [div_eq_mul_inv,mul_pow,mul_inv]
    ring
  · unfold clock
    refine (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hHigh Real.pi_pos.le) (by positivity))
      (by positivity) hγSq).trans_eq ?_
    simp only [div_eq_mul_inv,mul_pow,mul_inv]
    ring

/-- The exact clipped logarithm and the early Cauchy envelope cost
at most the ninth power of the common auxiliary growth. -/
theorem shortRangeComparison_clipped_shape_le_growth
    {N η width γCap K coefficient : ℝ} (hN : 1 ≤ N) (hη : 0 < η)
    (hWidth : 0 < width) (hWidthCap : width ≤ γCap) (hRatio : γCap/width ≤ N^2)
    (hCoef : coefficient ≤ K*(N^η)^8) (hK : 0 ≤ K) :
    coefficient*(2+Real.log (γCap/width)) ≤ (K*(2+2/η))*(N^η)^9 := by
  have hRatio' : γCap/width ≤ N^(2:ℝ) := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact hRatio
  have hLog := two_add_log_ratio_le_rpow hN hWidth hWidthCap (by norm_num) hη hRatio'
  have hRatio₁ : 1 ≤ γCap/width := (le_div_iff₀ hWidth).mpr (by simpa only [one_mul] using hWidthCap)
  have hLog₀ := Real.log_nonneg hRatio₁
  exact (mul_le_mul hCoef hLog (by linarith only [hLog₀]) (by positivity)).trans_eq (by ring)

end LevyProbe
