module

public import Gaussian.ShiftCharacteristicLaw

/-! A logarithmic variance gives a power gain away from the Fourier origin. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- The exact angular-to-Fourier normalization of the Gaussian variance
lower bound. The arbitrary Gaussian mean does not affect damping. -/
theorem norm_charFun_gaussianReal_fourier_le_of_log_variance
    {N c σ ξ b : ℝ} (hN : 1 ≤ N) (hc : 0 ≤ c) (hσ : 0 ≤ σ) (hξ : σ ≤ |ξ|)
    (v : ℝ≥0) (hv : c*Real.log N ≤ (v:ℝ)) :
    ‖charFun (gaussianReal b v) (2*Real.pi*ξ)‖ ≤ N^(-(2*Real.pi^2*c*σ^2)) := by
  let s := 2*Real.pi*ξ
  have hMoment : ‖charFun (gaussianReal b v) s‖ = Real.exp (-((v:ℝ)*s^2/2)) := by
    rw [charFun_gaussianReal,sub_eq_add_neg,Complex.exp_add,norm_mul,← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul]
    have hCast : -((v:ℂ)*(s:ℂ)^2/2) = ((-((v:ℝ)*s^2/2):ℝ):ℂ) := by push_cast; rfl
    rw [hCast,← Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hFreq : σ^2 ≤ ξ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hσ hξ 2
  have hDom : 2*Real.pi^2*c*σ^2*Real.log N ≤ (v:ℝ)*s^2/2 := calc
    _ = (c*Real.log N)*(2*Real.pi^2*σ^2) := by ring
    _ ≤ (v:ℝ)*(2*Real.pi^2*σ^2) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ (v:ℝ)*(2*Real.pi^2*ξ^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFreq (by positivity)) v.coe_nonneg
    _ = _ := by unfold s; ring
  change ‖charFun (gaussianReal b v) s‖ ≤ _
  rw [hMoment,Real.rpow_def_of_pos hN₀]
  apply Real.exp_le_exp.mpr
  nlinarith only [hDom]

/-- A controlled Gaussian characteristic approximation retains the same
power damping on every frequency between the fixed cutoff and the
source estimate's growing window. -/
theorem norm_charFun_fourier_le_of_gaussian_log_approximation
    (μ : Measure ℝ) {N c σ ξ b ε : ℝ} (hN : 1 ≤ N) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hξ : σ ≤ |ξ|) (v : ℝ≥0) (hv : c*Real.log N ≤ (v:ℝ))
    (hApprox : ‖charFun μ (2*Real.pi*ξ)-charFun (gaussianReal b v) (2*Real.pi*ξ)‖ ≤ ε) :
    ‖charFun μ (2*Real.pi*ξ)‖ ≤ N^(-(2*Real.pi^2*c*σ^2))+ε := by
  let x := charFun μ (2*Real.pi*ξ)
  let y := charFun (gaussianReal b v) (2*Real.pi*ξ)
  calc
    ‖x‖ = ‖y+(x-y)‖ := by congr 1; abel
    _ ≤ ‖y‖+‖x-y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_charFun_gaussianReal_fourier_le_of_log_variance hN hc hσ hξ v hv) hApprox

end LevyProbe
