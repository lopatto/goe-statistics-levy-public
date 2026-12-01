module

public import Gaussian.GOECDFResolventTransfer
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Spectrally weighted resolvents and their deterministic CDF error. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The derivative of the real spectral test in the weighted Stieltjes error. -/
def shiftWeightedPoleDerivative (f : ℝ → ℝ) (E η a : ℝ) : ℂ :=
  Complex.ofReal (deriv (deriv f) a) * helfferScalarResolvent a E η -
    Complex.ofReal (deriv f a) * helfferScalarResolvent a E η ^ 2

theorem hasDerivAt_shiftWeightedPole (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (a E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (fun x => Complex.ofReal (deriv f x) * helfferScalarResolvent x E η)
      (shiftWeightedPoleDerivative f E η a) a := by
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) f from hf)).2.2
  have hCast := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a
    ((hf'.differentiable (by norm_num) a).hasDerivAt)
  have hDiff := hCast.fun_mul (hasDerivAt_helfferScalarResolvent_spectral a E hη)
  change HasDerivAt (fun x => Complex.ofReal (deriv f x) * helfferScalarResolvent x E η)
    (Complex.ofReal (deriv (deriv f) a) * helfferScalarResolvent a E η +
    Complex.ofReal (deriv f a) * (-(helfferScalarResolvent a E η)^2)) a at hDiff
  simpa only [shiftWeightedPoleDerivative, sub_eq_add_neg, mul_neg] using hDiff

theorem integrable_shiftWeightedPoleDerivative {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (shiftWeightedPoleDerivative f E η) := by
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) f from hf)).2.2
  have hR : Continuous (fun a => helfferScalarResolvent a E η) := continuous_iff_continuousAt.mpr
    fun a => (hasDerivAt_helfferScalarResolvent_spectral a E hη).continuousAt
  have hC : Continuous (shiftWeightedPoleDerivative f E η) :=
    ((Complex.continuous_ofReal.comp hf'.continuous_deriv_one).mul hR).sub
      ((Complex.continuous_ofReal.comp hf'.continuous).mul (hR.pow _))
  have hC' : HasCompactSupport (fun a : ℝ => Complex.ofReal (deriv f a)) :=
    hfs.deriv.comp_left Complex.ofReal_zero
  have hC'' : HasCompactSupport (fun a : ℝ => Complex.ofReal (deriv (deriv f) a)) :=
    hfs.deriv.deriv.comp_left Complex.ofReal_zero
  exact hC.integrable_of_hasCompactSupport (hC''.mul_right.sub hC'.mul_right)

/-- CDF error against the weighted pole is bounded by the full derivative
kernel. The weight multiplying the CDF discrepancy may vary with energy. -/
theorem norm_integral_shiftWeightedPole_sub_le_of_cdf_discrepancy
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0)
    {K : ℝ → ℝ} (hK : ∀ a, |μ.real (Iic a) - ν.real (Iic a)| ≤ K a)
    (hI : Integrable (fun a => K a * ‖shiftWeightedPoleDerivative f E η a‖)) :
    ‖(∫ a, Complex.ofReal (deriv f a) * helfferScalarResolvent a E η ∂μ) -
      (∫ a, Complex.ofReal (deriv f a) * helfferScalarResolvent a E η ∂ν)‖ ≤
      ∫ a, K a * ‖shiftWeightedPoleDerivative f E η a‖ := by
  let g (a : ℝ) := Complex.ofReal (deriv f a) * helfferScalarResolvent a E η
  let D := shiftWeightedPoleDerivative f E η
  have hD : Integrable D := integrable_shiftWeightedPoleDerivative hf hfs E hη
  have hgS : HasCompactSupport g := by
    have h : HasCompactSupport (fun a : ℝ => Complex.ofReal (deriv f a)) :=
      hfs.deriv.comp_left Complex.ofReal_zero
    exact h.mul_right
  have hLim : Tendsto g atTop (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hgS
    exact (hgS.filter_mono _root_.atTop_le_cocompact).tendsto
  have hTail (a : ℝ) : g a = -(∫ x in Ici a, D x) := by
    have hF := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x (_ : x ∈ Ici a) => hasDerivAt_shiftWeightedPole f hf x E hη)
      hD.integrableOn hLim
    rw [integral_Ici_eq_integral_Ioi, hF, zero_sub, neg_neg]
  exact norm_integral_sub_le_of_cdf_discrepancy hD hTail hK hI

theorem norm_shiftWeightedPoleDerivative_le (f : ℝ → ℝ) (E η a : ℝ) :
    ‖shiftWeightedPoleDerivative f E η a‖ ≤
      |deriv (deriv f) a| * ‖helfferScalarResolvent a E η‖ +
      |deriv f a| * ‖helfferScalarResolvent a E η‖^2 := by
  unfold shiftWeightedPoleDerivative
  calc
    _ ≤ ‖Complex.ofReal (deriv (deriv f) a) * helfferScalarResolvent a E η‖ +
        ‖Complex.ofReal (deriv f a) * (helfferScalarResolvent a E η ^ 2)‖ := norm_sub_le _ _
    _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]

end LevyProbe
