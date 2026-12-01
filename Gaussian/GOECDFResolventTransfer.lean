module

public import Gaussian.GOECDFTestTransfer
public import Gaussian.ShiftHelfferIntegrable
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The CDF transfer for the scalar Stieltjes pole and its square. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace LevyProbe

private theorem norm_helfferScalarResolvent_sq_eq (a E η : ℝ) :
    ‖helfferScalarResolvent a E η‖^2 = ((a - E)^2 + η^2)⁻¹ := by
  rw [helfferScalarResolvent, norm_inv, inv_pow, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, zero_sub, mul_one, add_zero]
  ring

/-- The squared scalar resolvent has the exact Cauchy mass. -/
theorem integral_norm_helfferScalarResolvent_sq (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (∫ a, ‖helfferScalarResolvent a E η‖^2) = Real.pi / |η| := by
  let γ : NNReal := ⟨|η|, abs_nonneg _⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.mp (abs_pos.mpr hη).ne'
  have hPoint (a : ℝ) :
      ‖helfferScalarResolvent a E η‖^2 = (Real.pi / |η|) * cauchyPDFReal E γ a := by
    rw [norm_helfferScalarResolvent_sq_eq, cauchyPDFReal_def]
    change ((a - E)^2 + η^2)⁻¹ = (Real.pi / |η|) *
      (Real.pi⁻¹ * |η| * ((a - E)^2 + |η|^2)⁻¹)
    rw [sq_abs]
    field_simp [Real.pi_pos.ne', (abs_pos.mpr hη).ne']
  simp_rw [hPoint, integral_const_mul, integral_cauchyPDFReal_eq_one _ hγ, mul_one]

/-- The scalar pole differentiated in its real spectral argument. -/
theorem hasDerivAt_helfferScalarResolvent_spectral (a E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (fun b => helfferScalarResolvent b E η) (-(helfferScalarResolvent a E η)^2) a := by
  have hCast : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 a := by
    change HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM (1 : ℝ)) a
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  have hd : HasDerivAt (fun x : ℝ => (x : ℂ) - (E : ℂ) - (η : ℂ) * Complex.I) 1 a := by
    simpa only [sub_zero] using HasDerivAt.fun_sub
      (HasDerivAt.fun_sub hCast (hasDerivAt_const a (E : ℂ)))
      (hasDerivAt_const a ((η : ℂ) * Complex.I))
  have hden : (a : ℂ) - (E : ℂ) - (η : ℂ) * Complex.I ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    simp [Complex.mul_im, hη] at him
  simpa only [helfferScalarResolvent, div_eq_mul_inv, inv_pow, neg_one_mul] using hd.fun_inv hden

private theorem tendsto_helfferScalarResolvent_spectral_atTop (E η : ℝ) :
    Tendsto (fun a => helfferScalarResolvent a E η) atTop (𝓝 0) := by
  let z (a : ℝ) : ℂ := (a : ℂ) - (E : ℂ) - (η : ℂ) * Complex.I
  have hlow (a : ℝ) : a - E ≤ ‖z a‖ := by
    have hr : (z a).re = a - E := by simp [z, Complex.mul_re]
    exact (le_abs_self _).trans (by simpa only [hr] using Complex.abs_re_le_norm (z a))
  have hSub : Tendsto (fun a : ℝ => a - E) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-E) tendsto_id
  have hz : Tendsto (fun a => ‖z a‖) atTop atTop := tendsto_atTop_mono hlow hSub
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [helfferScalarResolvent, norm_inv, Function.comp_def, z] using tendsto_inv_atTop_zero.comp hz

private theorem hasDerivAt_helfferScalarResolvent_pow_spectral (a E : ℝ) {η : ℝ} (hη : η ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    HasDerivAt (fun b => helfferScalarResolvent b E η ^ k)
      (-((k : ℂ) * helfferScalarResolvent a E η ^ (k+1))) a := by
  have h := (hasDerivAt_helfferScalarResolvent_spectral a E hη).pow k
  convert h using 1
  rw [show k+1 = k-1+2 by omega, pow_add]
  ring

private theorem integrable_helfferPolePowDerivative_and_bound (E : ℝ)
    {η : ℝ} (hη : η ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    let D (a : ℝ) := -((k : ℂ) * helfferScalarResolvent a E η ^ (k+1))
    Integrable D ∧ (∫ a, ‖D a‖) ≤ (k : ℝ) * (|η|⁻¹)^(k-1) * (Real.pi / |η|) := by
  intro D
  let c : ℝ := (k : ℝ) * (|η|⁻¹)^(k-1)
  have hI : Integrable (fun a => ‖helfferScalarResolvent a E η‖^2) :=
    Integrable.of_integral_ne_zero (by
      rw [integral_norm_helfferScalarResolvent_sq E hη]
      exact div_ne_zero Real.pi_pos.ne' (abs_pos.mpr hη).ne')
  have hPc : Continuous (fun a => helfferScalarResolvent a E η) :=
    continuous_iff_continuousAt.mpr fun a => (hasDerivAt_helfferScalarResolvent_spectral a E hη).continuousAt
  have hDc : Continuous D := (continuous_const.mul (hPc.pow _)).neg
  have hPoint (a : ℝ) : ‖D a‖ ≤ c * ‖helfferScalarResolvent a E η‖^2 := by
    have hBound := pow_le_pow_left₀ (norm_nonneg _)
      (norm_helfferScalarResolvent_le_inv_height a E hη) (k-1)
    change ‖-((k : ℂ) * helfferScalarResolvent a E η ^ (k+1))‖ ≤ _
    rw [norm_neg, norm_mul, Complex.norm_natCast, norm_pow,
      show k+1 = k-1+2 by omega, pow_add]
    change (k : ℝ) * (‖helfferScalarResolvent a E η‖^(k-1) *
      ‖helfferScalarResolvent a E η‖^2) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg _)) (sq_nonneg _)
  have hDI : Integrable D :=
    (hI.const_mul c).mono' hDc.measurable.aestronglyMeasurable (ae_of_all _ hPoint)
  refine ⟨hDI, ?_⟩
  calc
    _ ≤ ∫ a, c * ‖helfferScalarResolvent a E η‖^2 :=
      integral_mono hDI.norm (hI.const_mul c) hPoint
    _ = _ := by rw [integral_const_mul, integral_norm_helfferScalarResolvent_sq E hη]

/-- A uniform CDF discrepancy controls both the Stieltjes transform and its
spectral derivative. The cases \(k=1\) and \(k=2\) give the powers used in
BEYY v3 (5.4)–(5.6). -/
theorem norm_integral_helfferPolePow_sub_le_of_uniform_cdf_discrepancy
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) {k : ℕ} (hk : 1 ≤ k) {K : ℝ}
    (hK : ∀ a, |μ.real (Iic a) - ν.real (Iic a)| ≤ K) :
    ‖(∫ a, helfferScalarResolvent a E η ^ k ∂μ) -
       (∫ a, helfferScalarResolvent a E η ^ k ∂ν)‖ ≤
      K * ((k : ℝ) * (|η|⁻¹)^(k-1) * (Real.pi / |η|)) := by
  let D (a : ℝ) := -((k : ℂ) * helfferScalarResolvent a E η ^ (k+1))
  have hD := integrable_helfferPolePowDerivative_and_bound E hη hk
  have hTail (a : ℝ) : helfferScalarResolvent a E η ^ k = -(∫ t in Ici a, D t) := by
    have hLim : Tendsto (fun t => helfferScalarResolvent t E η ^ k) atTop (𝓝 0) := by
      simpa only [zero_pow (by omega : k ≠ 0)] using
        (tendsto_helfferScalarResolvent_spectral_atTop E η).pow k
    have hF := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t (_ : t ∈ Ici a) => hasDerivAt_helfferScalarResolvent_pow_spectral t E hη hk)
      hD.1.integrableOn hLim
    rw [integral_Ici_eq_integral_Ioi, hF, zero_sub, neg_neg]
  exact (norm_integral_sub_le_of_uniform_cdf_discrepancy hD.1 hTail hK).trans
    (mul_le_mul_of_nonneg_left hD.2 ((abs_nonneg _).trans (hK 0)))

end LevyProbe
