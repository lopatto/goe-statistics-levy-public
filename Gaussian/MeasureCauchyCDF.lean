module

public import Gaussian.FreeSpectralMeasureCDFVertical
public import Gaussian.FiniteVectorSpectralMeasure
public import Gaussian.EmpiricalCauchyCDF
import Mathlib.MeasureTheory.Measure.Real

/-! The same two-height Cauchy cutoff works for finite and free probability laws. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Cauchy-smoothed left mass of an arbitrary finite spectral law. -/
def measureCauchyCDF (ν : Measure ℝ) (E η : ℝ) : ℝ :=
  ∫ x, cauchyHalfLine η (x-E) ∂ν

private theorem integrable_cauchyHalfLine (ν : Measure ℝ) [IsFiniteMeasure ν] (E η : ℝ) :
    Integrable (fun x : ℝ => cauchyHalfLine η (x-E)) ν := by
  apply Integrable.of_bound (C := 1)
  · apply Continuous.aestronglyMeasurable
    unfold cauchyHalfLine
    fun_prop
  · apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_le]
    have h₁ : Real.arctan ((x-E)/η)/Real.pi < 1/2 := by
      apply (div_lt_iff₀ Real.pi_pos).2
      linarith only [Real.arctan_lt_pi_div_two ((x-E)/η)]
    have h₂ : -(1/2 : ℝ) < Real.arctan ((x-E)/η)/Real.pi := by
      apply (lt_div_iff₀ Real.pi_pos).2
      linarith only [Real.neg_pi_div_two_lt_arctan ((x-E)/η)]
    unfold cauchyHalfLine
    constructor <;> linarith only [h₁,h₂]

/-- The phase at positive height differs from a right angle by the
arctangent of its horizontal displacement divided by that height. -/
theorem pi_div_two_sub_arg_eq_arctan_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Real.pi/2-z.arg = Real.arctan (z.re/z.im) := by
  have hUp := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have hLo : 0 < z.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) ?_
    intro h
    exact hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  have hArg := Real.arctan_tan (x := Real.pi/2-z.arg) (by linarith) (by linarith)
  rwa [Real.tan_pi_div_two_sub,Complex.tan_arg,inv_div,eq_comm] at hArg

private theorem cauchyHalfLine_eq_one_sub_arg (E x : ℝ) {η : ℝ} (hη : 0 < η) :
    cauchyHalfLine η (x-E) = 1-(((E : ℂ)+(η : ℂ)*Complex.I-(x : ℂ)).arg)/Real.pi := by
  let z := (E : ℂ)+(η : ℂ)*Complex.I-(x : ℂ)
  have hI : z.im = η := by simp [z,Complex.mul_im]
  have hRe : z.re = E-x := by simp [z,Complex.mul_re]
  have hz : 0 < z.im := by rwa [hI]
  have hArg := pi_div_two_sub_arg_eq_arctan_of_im_pos hz
  rw [hI,hRe,← neg_sub x E,neg_div,Real.arctan_neg] at hArg
  change 1/2-Real.arctan ((x-E)/η)/Real.pi = 1-z.arg/Real.pi
  field_simp [Real.pi_ne_zero]
  linarith only [hArg]

/-- The measure smoothing agrees exactly with the logarithmic primitive at
variance time zero. -/
theorem measureCauchyCDF_eq_verticalFreeSpectralMeasureCDF_zero (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (E : ℝ) {η : ℝ} (hη : 0 < η) :
    measureCauchyCDF ν E η = verticalFreeSpectralMeasureCDF ν 0 E η := by
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  let f := fun x : ℝ => (z-(x : ℂ)).arg
  have hF : Integrable f ν := by
    apply Integrable.of_bound (C := Real.pi)
    · exact (Complex.measurable_arg.comp (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable
    · exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _
  unfold measureCauchyCDF
  simp_rw [cauchyHalfLine_eq_one_sub_arg E _ hη]
  change (∫ x, 1-f x/Real.pi ∂ν) = _
  rw [integral_sub (integrable_const _) (hF.div_const Real.pi),integral_div,integral_const,
    Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  simp only [verticalFreeSpectralMeasureCDF,spectralMeasureFreeCDFAt,affineFreeCDFAt,
    affineLogArgument,affineSpectralPosition,id_eq,Complex.log_im,Complex.ofReal_zero,zero_mul,
    add_zero,zero_div,Complex.zero_im,z,f]

/-- Two-height smoothing differs from the closed left mass by at most the
same Poisson bound as for a finite spectrum, even when the law has atoms. -/
theorem abs_twoHeight_measureCauchyCDF_sub_measureReal_Iic_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    |2*measureCauchyCDF ν E η-measureCauchyCDF ν E (2*η)-ν.real (Iic E)| ≤
      4*η*(spectralMeasureStieltjes ν ((E : ℂ)+(η : ℂ)*Complex.I)).im := by
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  have hZ : z.im = η := by simp [z,Complex.mul_im]
  let χ := (Iic E).indicator (fun _ : ℝ => (1 : ℝ))
  have hχ : Integrable χ ν := (integrable_const _).indicator measurableSet_Iic
  have hχeq : (∫ x, χ x ∂ν) = ν.real (Iic E) := by
    simp only [χ,integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one]
  let F := fun x : ℝ => twoHeightHalfLine η (x-E)-χ x
  have hF : Integrable F ν := ((integrable_cauchyHalfLine ν E η).const_mul 2).sub
    (integrable_cauchyHalfLine ν E (2*η)) |>.sub hχ
  have hEq : (∫ x, F x ∂ν) = 2*measureCauchyCDF ν E η-measureCauchyCDF ν E (2*η)-ν.real (Iic E) := by
    let L := fun x : ℝ => 2*cauchyHalfLine η (x-E)
    let R := fun x : ℝ => cauchyHalfLine (2*η) (x-E)
    have hL : Integrable L ν := (integrable_cauchyHalfLine ν E η).const_mul 2
    have hR : Integrable R ν := integrable_cauchyHalfLine ν E (2*η)
    have hSub : (∫ x, (L-R) x ∂ν) = (∫ x, L x ∂ν)-(∫ x, R x ∂ν) := integral_sub hL hR
    calc
      _ = (∫ x, (L-R) x-χ x ∂ν) := rfl
      _ = _ := by
        rw [integral_sub (hL.sub hR) hχ,hSub,hχeq]
        unfold L R measureCauchyCDF
        rw [integral_const_mul]
  have hBound (x : ℝ) : ‖F x‖ ≤ 4*η*(spectralCauchyKernel z x).im := by
    have hK : (spectralCauchyKernel z x).im = η/((x-E)^2+η^2) := by
      rw [spectralCauchyKernel_im,hZ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp only [z,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
        zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add,pow_two]
      ring_nf
    rw [Real.norm_eq_abs,hK,show 4*η*(η/((x-E)^2+η^2)) = 4*η^2/((x-E)^2+η^2) by ring]
    simpa only [F,χ,indicator_apply,mem_Iic,sub_nonpos] using
      abs_twoHeightHalfLine_sub_indicator_le_poisson (d := x-E) hη
  have hInt := (integrable_spectralCauchyKernel ν (hZ ▸ hη)).im.const_mul (4*η)
  rw [← hEq,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hF.norm hInt hBound).trans_eq ?_)
  rw [integral_const_mul,integral_im (integrable_spectralCauchyKernel ν (hZ ▸ hη))]
  rfl

/-- The exact hard CDF of a finite vector law is its normalized rank count. -/
theorem finiteVectorSpectralMeasure_real_Iic_eq_empiricalSpectralCDF {n : ℕ}
    (v : Fin n → ℝ) (E : ℝ) : (finiteVectorSpectralMeasure v).real (Iic E) = empiricalSpectralCDF v E := by
  rw [finiteVectorSpectralMeasure_real_apply v measurableSet_Iic,empiricalSpectralCDF,
    finiteVectorSpectralCount,div_eq_inv_mul]
  rfl

end LevyProbe
