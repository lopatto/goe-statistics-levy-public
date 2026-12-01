module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The Fourier normalization of the real Cauchy kernel. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped FourierTransform NNReal

namespace LevyProbe

private theorem integrable_exp_neg_mul_abs (a : ℝ) (ha : 0 < a) :
    Integrable (fun z : ℝ => (Real.exp (-a * |z|) : ℂ)) := by
  have hPos : IntegrableOn (fun z : ℝ => (Real.exp (-a * |z|) : ℂ)) (Ioi 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr
      (integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ)) (by simpa using ha) 0)
    intro z hz
    dsimp only
    rw [abs_of_nonneg (le_of_lt hz), Complex.ofReal_exp]
    push_cast
    rfl
  have hNeg : IntegrableOn (fun z : ℝ => (Real.exp (-a * |z|) : ℂ)) (Iic 0) := by
    refine (integrableOn_congr_fun ?_ measurableSet_Iic).mpr
      (integrableOn_exp_mul_complex_Iic (a := (a : ℂ)) (by simpa using ha) 0)
    intro z hz
    dsimp only
    rw [abs_of_nonpos hz, Complex.ofReal_exp]
    push_cast
    simp
  simpa only [Iic_union_Ioi, integrableOn_univ] using hNeg.union hPos

/-- `universalityperturbation2`: the Fourier transform of the exponential
profile is the centered Cauchy density, with Mathlib's (2pi) frequency convention. -/
theorem fourier_exp_neg_abs_eq_cauchyPDFReal {scale : ℝ≥0} (hscale : 0 < scale) (x : ℝ) :
    𝓕 (fun z : ℝ => (Real.exp (-(2 * Real.pi * (scale : ℝ)) * |z|) : ℂ)) x =
      (cauchyPDFReal 0 scale x : ℂ) := by
  let a : ℝ := 2 * Real.pi * (scale : ℝ)
  let b : ℝ := 2 * Real.pi * x
  have hs : 0 < (scale : ℝ) := hscale
  have ha : 0 < a := by dsimp [a]; positivity
  let f (z : ℝ) : ℂ := Complex.exp ((-(b : ℂ)) * z * Complex.I) *
    (Real.exp (-a * |z|) : ℂ)
  let posExp : ℂ := -(a : ℂ) - (b : ℂ) * Complex.I
  let negExp : ℂ := (a : ℂ) - (b : ℂ) * Complex.I
  have hposExp : posExp.re < 0 := by simpa [posExp, Complex.mul_re] using ha
  have hnegExp : 0 < negExp.re := by simpa [negExp, Complex.mul_re] using ha
  have hInt : Integrable f :=
    (integrable_exp_neg_mul_abs a ha).mono (by dsimp [f]; fun_prop) <|
      ae_of_all _ fun z => by
        simp [f, Complex.norm_exp, Complex.mul_re]
  have hPos : (∫ z in Ioi 0, f z) = -1 / posExp := by
    rw [← show (∫ z : ℝ in Ioi 0, Complex.exp (posExp * z)) = -1 / posExp by
      simpa using integral_exp_mul_complex_Ioi hposExp 0]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    dsimp [f, posExp]
    rw [abs_of_nonneg (le_of_lt hz), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hNeg : (∫ z in Iic 0, f z) = 1 / negExp := by
    rw [← show (∫ z : ℝ in Iic 0, Complex.exp (negExp * z)) = 1 / negExp by
      simpa using integral_exp_mul_complex_Iic hnegExp 0]
    refine setIntegral_congr_fun measurableSet_Iic fun z hz => ?_
    dsimp [f, negExp]
    rw [abs_of_nonpos hz, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpos : posExp ≠ 0 := fun h => hposExp.ne (by simp [h])
  have hneg : negExp ≠ 0 := fun h => hnegExp.ne' (by simp [h])
  have hProd : posExp * negExp = -((a : ℂ)^2 + (b : ℂ)^2) := by
    calc
      _ = -((a : ℂ)^2) + ((b : ℂ) * Complex.I)^2 := by dsimp [posExp, negExp]; ring
      _ = _ := by rw [mul_pow, Complex.I_sq]; ring
  have hDiff : posExp - negExp = -2 * (a : ℂ) := by dsimp [posExp, negExp]; ring
  have hProfile : (-(1 : ℂ)) / posExp + 1 / negExp = cauchyPDFReal 0 scale x := by
    calc
      _ = (posExp - negExp) / (posExp * negExp) := by
        field_simp [hpos, hneg]
        ring
      _ = (2 * (a : ℂ)) / ((a : ℂ)^2 + (b : ℂ)^2) := by
        rw [hDiff, hProd, show (-2 : ℂ) * (a : ℂ) = -(2 * (a : ℂ)) by ring, neg_div_neg_eq]
      _ = _ := by
        rw [cauchyPDFReal_def, sub_zero]
        dsimp [a, b]
        push_cast
        have hden : ((x : ℂ)^2 + (scale : ℂ)^2) ≠ 0 := by
          have hReal : 0 < x^2 + (scale : ℝ)^2 := by positivity
          exact_mod_cast hReal.ne'
        have hden' : ((2 : ℂ) * Real.pi * scale)^2 + (2 * Real.pi * x)^2 ≠ 0 := by
          rw [show ((2 : ℂ) * Real.pi * scale)^2 + (2 * Real.pi * x)^2 =
            (2 * Real.pi)^2 * ((x : ℂ)^2 + (scale : ℂ)^2) by ring]
          exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')) hden
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hdenSwap : ((scale : ℂ)^2 + (x : ℂ)^2) ≠ 0 := by
          simpa only [add_comm] using hden
        field_simp [hden, hdenSwap, hden', hpi]
        ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hf : (fun z : ℝ => Complex.exp ((↑(-2 * Real.pi * z * x) * Complex.I)) *
      (Real.exp (-(2 * Real.pi * (scale : ℝ)) * |z|) : ℂ)) = f := by
    funext z
    dsimp [f, a, b]
    congr 2
    push_cast
    ring
  rw [hf, ← integral_add_compl measurableSet_Ioi hInt, compl_Ioi, hPos, hNeg]
  exact hProfile

/-- `universalityperturbation2`: the characteristic function of the centered
Cauchy law has exponent `-scale * |frequency|`, with no (2pi) factor. -/
theorem charFun_cauchyMeasure_zero (scale : ℝ≥0) (frequency : ℝ) :
    charFun (cauchyMeasure 0 scale) frequency = Complex.exp (↑(-(scale : ℝ) * |frequency|)) := by
  rcases eq_or_ne scale 0 with rfl | hscale
  · simp [cauchyMeasure_zero_scale, charFun_dirac]
  have hpos : 0 < scale := by positivity
  let g (z : ℝ) : ℂ := (Real.exp (-(2 * Real.pi * (scale : ℝ)) * |z|) : ℂ)
  let pdf (x : ℝ) : ℂ := (cauchyPDFReal 0 scale x : ℂ)
  have hg : Integrable g := integrable_exp_neg_mul_abs _ (by positivity)
  have hpdf : Integrable pdf :=
    Complex.ofRealCLM.integrable_comp (integrable_cauchyPDFReal 0)
  have hcont : Continuous g := by dsimp [g]; fun_prop
  have hF : 𝓕 g = pdf := funext (fourier_exp_neg_abs_eq_cauchyPDFReal hpos)
  have hInv : 𝓕⁻ pdf = g := hF ▸ hcont.fourierInv_fourier_eq hg (hF.symm ▸ hpdf)
  have hchar : charFun (cauchyMeasure 0 scale) frequency = 𝓕⁻ pdf (frequency / (2 * Real.pi)) := by
    rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero _ hscale,
      integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 scale)
        (ae_of_all _ fun x => by simp [cauchyPDF_def]),
      Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with x
    rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hscale x).le, Complex.real_smul, smul_eq_mul]
    dsimp [pdf]
    rw [mul_comm]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
    simp
  rw [hchar, hInv]
  dsimp [g]
  rw [Complex.ofReal_exp, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

end LevyProbe
