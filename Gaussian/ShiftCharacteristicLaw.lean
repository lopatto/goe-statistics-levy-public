module

public import Gaussian.ShiftCharacteristicODE
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Characteristic-function comparison with the exact auxiliary mean and variance. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff NNReal

namespace LevyProbe

/-- The derivative of the characteristic function of an integrable real observation. -/
theorem deriv_charFun_eq_integral_exp_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hMoment : MemLp (id : ℝ → ℝ) 1 μ) (s : ℝ) :
    deriv (charFun μ) s = Complex.I * ∫ x : ℝ, (x : ℂ) * Complex.exp (s * x * Complex.I) ∂μ := by
  simpa only [iteratedDeriv_one, pow_one] using
    (iteratedDeriv_charFun (μ := μ) (n := 1) (t := s) (by simpa only [Nat.cast_one] using hMoment))

private theorem charFun_gaussianReal_zero_eq_exp {v : ℝ≥0} (s : ℝ) :
    charFun (gaussianReal 0 v) s = (Real.exp (-((v : ℝ) * s^2 / 2)) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- universalityperturbation2: the source derivative error controls the characteristic
function's distance from the Gaussian with the exact variance. -/
theorem norm_charFun_sub_gaussianReal_le_of_deriv_error {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hMoment : MemLp (id : ℝ → ℝ) 1 μ) (v : ℝ≥0) {R ε : ℝ}
    (hBound : ∀ x ∈ Icc (-R) R, ‖deriv (charFun μ) x + ((v : ℝ) * x) • charFun μ x‖ ≤ ε)
    {s : ℝ} (hs : |s| ≤ R) :
    ‖charFun μ s - charFun (gaussianReal 0 v) s‖ ≤ |s| * ε := by
  have hC : ContDiff ℝ 1 (charFun μ) :=
    contDiff_charFun (μ := μ) (n := 1) (by simpa only [Nat.cast_one] using hMoment)
  let err (x : ℝ) := deriv (charFun μ) x + ((v : ℝ) * x) • charFun μ x
  have hErr : Continuous err := hC.continuous_deriv_one.add ((continuous_const.mul continuous_id).smul hC.continuous)
  have hODE (x : ℝ) (_hx : x ∈ Icc (-R) R) :
      HasDerivAt (charFun μ) ((-(v : ℝ) * x) • charFun μ x + err x) x := by
    have h := (hC.differentiable (by norm_num) x).hasDerivAt
    have hValue : (-(v : ℝ) * x) • charFun μ x + err x = deriv (charFun μ) x := by
      unfold err
      rw [neg_mul, neg_smul]
      abel
    rwa [hValue]
  rw [charFun_gaussianReal_zero_eq_exp]
  exact norm_shiftCharacteristic_sub_gaussian_le_of_ode_abs v.2 (by simp) hErr.continuousOn hBound hODE hs

/-- universalityperturbation2: a lower bound on the variance gives the damping estimate
needed for the initial Fourier cutoff in LSY (7.20). -/
theorem norm_charFun_le_of_gaussian_deriv_error {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hMoment : MemLp (id : ℝ → ℝ) 1 μ) (v : ℝ≥0) {V R ε : ℝ} (hV : V ≤ v)
    (hBound : ∀ x ∈ Icc (-R) R, ‖deriv (charFun μ) x + ((v : ℝ) * x) • charFun μ x‖ ≤ ε)
    {s : ℝ} (hs : |s| ≤ R) :
    ‖charFun μ s‖ ≤ Real.exp (-(V * s^2 / 2)) + |s| * ε := by
  have h := norm_charFun_sub_gaussianReal_le_of_deriv_error hMoment v hBound hs
  have hΓ : ‖charFun (gaussianReal 0 v) s‖ = Real.exp (-((v : ℝ) * s^2 / 2)) := by
    rw [charFun_gaussianReal_zero_eq_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hTri : ‖charFun μ s‖ ≤ ‖charFun μ s - charFun (gaussianReal 0 v) s‖ +
      ‖charFun (gaussianReal 0 v) s‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (charFun μ s - charFun (gaussianReal 0 v) s) (charFun (gaussianReal 0 v) s)
  have hDamp : ‖charFun (gaussianReal 0 v) s‖ ≤ Real.exp (-(V * s^2 / 2)) := by
    rw [hΓ]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hV (sq_nonneg s)]
  exact hTri.trans ((add_le_add h hDamp).trans_eq (add_comm _ _))

/-- universalityperturbation2: translating both laws preserves the characteristic-function
error, with the Gaussian mean carried exactly into Fourier inversion. -/
theorem norm_charFun_translate_sub_gaussianReal_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (b s : ℝ) :
    ‖charFun (μ.map (fun x => x + b)) s - charFun (gaussianReal b v) s‖ =
      ‖charFun μ s - charFun (gaussianReal 0 v) s‖ := by
  have hMap : (gaussianReal 0 v).map (fun x : ℝ => x + b) = gaussianReal b v := by
    simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := v) b)
  rw [← hMap, charFun_map_add_const, charFun_map_add_const, ← sub_mul, norm_mul]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

end LevyProbe
