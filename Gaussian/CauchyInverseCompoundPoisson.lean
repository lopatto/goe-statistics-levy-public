module

public import Gaussian.CauchyCompoundEnvelope
public import Gaussian.ProbabilityCharFunDensity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Quantitative Cauchy density bounds after subtracting an independent compound Poisson law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped FourierTransform NNReal

namespace LevyProbe

private theorem charFun_eq_alternating_count_of_conv {μ jump : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure jump] {rate scale : ℝ≥0}
    (hConv : μ ∗ realCompoundPoissonMeasure rate jump = cauchyMeasure 0 scale) (t : ℝ) :
    charFun μ t = (Real.exp (2 * (rate : ℝ)) : ℂ) *
      weightedCharacteristicTransform (realCompoundPoissonMarkedMeasure rate jump)
        Prod.snd alternatingCountWeight t * (Real.exp (-(scale : ℝ) * |t|) : ℂ) := by
  let U : ℂ := (rate : ℂ)
  let J : ℂ := charFun jump t
  have hChar : charFun μ t * Complex.exp (U * (J - 1)) =
      Complex.exp (↑(-(scale : ℝ) * |t|)) := by
    simpa only [charFun_conv, charFun_realCompoundPoissonMeasure, charFun_cauchyMeasure_zero, U, J] using
      congrArg (fun ν : Measure ℝ => charFun ν t) hConv
  have hInv : Complex.exp (U * (J-1)) *
      (Complex.exp (2*U) * Complex.exp (-U - U*J)) = 1 := by
    simp only [← Complex.exp_add]
    rw [show U * (J-1) + (2*U + (-U - U*J)) = 0 by ring, Complex.exp_zero]
  calc
    _ = charFun μ t * (Complex.exp (U * (J-1)) *
        (Complex.exp (2*U) * Complex.exp (-U - U*J))) := by rw [hInv, mul_one]
    _ = (Complex.exp (2*U) * Complex.exp (-U - U*J)) *
        (charFun μ t * Complex.exp (U * (J-1))) := by ring
    _ = _ := by
      rw [hChar, weightedCharacteristicTransform_alternatingCount, Complex.ofReal_exp, Complex.ofReal_exp]
      congr 2
      push_cast
      rfl

/-- `universalityperturbation2`: if convolution with the removed jumps
recovers the full Cauchy law, the inverse characteristic density is the
signed Cauchy average over the same finite jump process. -/
theorem probabilityCharFunDensity_eq_alternating_count_of_conv {μ jump : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure jump] {rate scale : ℝ≥0}
    (hs : 0 < scale) (hConv : μ ∗ realCompoundPoissonMeasure rate jump = cauchyMeasure 0 scale) :
    probabilityCharFunDensity μ = fun x => Real.exp (2 * (rate : ℝ)) *
      cauchyWeightedDensity (realCompoundPoissonMarkedMeasure rate jump)
        Prod.snd alternatingCountWeight scale x := by
  funext x
  let P (ξ : ℝ) :=
    weightedCharacteristicTransform (realCompoundPoissonMarkedMeasure rate jump)
      Prod.snd alternatingCountWeight (2 * Real.pi * ξ) *
        (Real.exp (-(2 * Real.pi * (scale : ℝ)) * |ξ|) : ℂ)
  have hP (ξ : ℝ) : charFun μ (2 * Real.pi * ξ) = (Real.exp (2 * (rate : ℝ)) : ℂ) * P ξ := by
    dsimp only [P]
    rw [charFun_eq_alternating_count_of_conv hConv, mul_assoc]
    congr 2
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    congr 2
    ring
  have hF : 𝓕 (fun ξ : ℝ => charFun μ (2 * Real.pi * ξ)) x =
      (Real.exp (2 * (rate : ℝ)) : ℂ) * 𝓕 P x := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [hP]
    ring
  rw [probabilityCharFunDensity, cauchyWeightedDensity_eq_fourier measurable_snd
    measurable_alternatingCountWeight (fun y => (abs_alternatingCountWeight y).le) hs, hF]
  change ((Real.exp (2 * (rate : ℝ)) : ℂ) * 𝓕 P x).re =
    Real.exp (2 * (rate : ℝ)) * (𝓕 P x).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- `universalityperturbation2`: the spatial derivative of the cutoff
Cauchy heat density is bounded by the full Cauchy profile, with the
expected scale power and explicit compound Poisson factor. -/
theorem abs_iteratedDeriv_probabilityCharFunDensity_le_of_conv {μ jump : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure jump] {rate cutoff bound scale : ℝ≥0}
    (hs : 0 < scale) (hConv : μ ∗ realCompoundPoissonMeasure rate jump = cauchyMeasure 0 scale)
    (hJump : jump ≤ bound • cauchyMeasure 0 cutoff) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (probabilityCharFunDensity μ) x| ≤
      Real.exp ((rate : ℝ)*((bound : ℝ)+1)) *
        (1 + (rate : ℝ)*(bound : ℝ)*((cutoff : ℝ)/(scale : ℝ))) *
        ((k.factorial : ℝ)/(scale : ℝ)^k) * cauchyPDFReal 0 scale x := by
  rw [probabilityCharFunDensity_eq_alternating_count_of_conv hs hConv,
    iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (Real.exp_pos _)]
  let coeff := (k.factorial : ℝ) / (scale : ℝ)^k
  let A := Real.exp (2 * (rate : ℝ))
  let B := Real.exp ((rate : ℝ)*((bound : ℝ)-1))
  let C := 1 + (rate : ℝ)*(bound : ℝ)*((cutoff : ℝ)/(scale : ℝ))
  let I := ∫ y : ℕ × ℝ, cauchyPDFReal 0 scale (x-y.2) ∂(realCompoundPoissonMarkedMeasure rate jump)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hCoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hProduct : A*B = Real.exp ((rate : ℝ)*((bound : ℝ)+1)) := by
    dsimp [A, B]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ A * (coeff * I) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact abs_iteratedDeriv_cauchyWeightedDensity_le measurable_snd
        measurable_alternatingCountWeight (fun y => (abs_alternatingCountWeight y).le) hs k x
    _ ≤ A * (coeff * (B * C * cauchyPDFReal 0 scale x)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply mul_le_mul_of_nonneg_left _ hCoeff
      exact integral_cauchyPDFReal_markedCompoundPoisson_le rate hJump hs x
    _ = _ := by
      rw [← hProduct]
      dsimp only [coeff, C]
      ring

end LevyProbe
