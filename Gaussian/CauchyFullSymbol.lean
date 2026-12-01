module

public import Gaussian.CauchyFourier
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The exact untruncated Cauchy Lévy symbol in the normalization of LSY (3.88). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace LevyProbe

private theorem integral_cos_cauchyMeasure (scale : ℝ≥0) (t : ℝ) :
    (∫ x, Real.cos (t * x) ∂(cauchyMeasure 0 scale)) = Real.exp (-(scale : ℝ) * |t|) := by
  let μ := cauchyMeasure 0 scale
  have hInt : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ) (μ := μ)).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  calc
    _ = ∫ x, (Complex.exp ((t : ℂ) * x * Complex.I)).re ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]
    _ = (charFun μ t).re := by rw [charFun_apply_real]; exact integral_re hInt
    _ = _ := by
      change (charFun (cauchyMeasure 0 scale) t).re = _
      rw [charFun_cauchyMeasure_zero, ← Complex.ofReal_exp, Complex.ofReal_re]

private theorem integral_regularized_cauchy_deficit {scale : ℝ≥0} (hs : 0 < scale) (t : ℝ) :
    (∫ x : ℝ, (1 - Real.cos (t * x)) / (x^2 + (scale : ℝ)^2)) =
      Real.pi / (scale : ℝ) * (1 - Real.exp (-(scale : ℝ) * |t|)) := by
  let μ := cauchyMeasure 0 scale
  have hCos : Integrable (fun x : ℝ => Real.cos (t * x)) μ :=
    (integrable_const (1 : ℝ) (μ := μ)).mono' (by fun_prop)
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hA : (∫ x, 1 - Real.cos (t * x) ∂μ) =
      1 - Real.exp (-(scale : ℝ) * |t|) := by
    rw [integral_sub (integrable_const _) hCos, integral_cos_cauchyMeasure]
    simp [μ]
  have hB : (∫ x, 1 - Real.cos (t * x) ∂μ) =
      ((scale : ℝ) / Real.pi) * ∫ x : ℝ, (1 - Real.cos (t * x)) / (x^2 + (scale : ℝ)^2) := by
    rw [show μ = volume.withDensity (cauchyPDF 0 scale) from
      cauchyMeasure_of_scale_ne_zero 0 hs.ne',
      integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 scale)
        (ae_of_all _ fun x => by simp [cauchyPDF_def]), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hs.ne' x).le, smul_eq_mul,
      cauchyPDFReal_def, sub_zero]
    ring
  rw [← hA, hB, ← mul_assoc]
  have hreal : 0 < (scale : ℝ) := hs
  rw [show Real.pi / (scale : ℝ) * ((scale : ℝ) / Real.pi) = 1 by
    field_simp [hreal.ne', Real.pi_ne_zero], one_mul]

private theorem integrable_regularized_cauchy_deficit {scale : ℝ≥0} (hs : 0 < scale) (t : ℝ) :
    Integrable (fun x : ℝ => (1 - Real.cos (t * x)) / (x^2 + (scale : ℝ)^2)) := by
  by_cases ht : t = 0
  · simp [ht]
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_regularized_cauchy_deficit hs]
  have hreal : 0 < (scale : ℝ) := hs
  have habs : 0 < |t| := abs_pos.mpr ht
  have hexp : Real.exp (-(scale : ℝ) * |t|) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hreal) habs)
  positivity

/-- `universalityperturbation2`: the untruncated symmetric Cauchy Lévy symbol
is `π |t|` when the jump density is `dx / x²` (LSY v4, (3.88)). -/
theorem integral_one_sub_cos_div_sq (t : ℝ) :
    Integrable (fun x : ℝ => (1 - Real.cos (t * x)) / x^2) ∧
      (∫ x : ℝ, (1 - Real.cos (t * x)) / x^2) = Real.pi * |t| := by
  let γ (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let regularized (n : ℕ) (x : ℝ) := (1 - Real.cos (t * x)) / (x^2 + (γ n : ℝ)^2)
  let integrand (x : ℝ) := (1 - Real.cos (t * x)) / x^2
  have hγPos (n : ℕ) : 0 < (γ n : ℝ) := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  have hγAnti : Antitone (fun n => (γ n : ℝ)) := by
    intro n m hnm
    change 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)
    rw [one_div, one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  have hγ : Tendsto (fun n => (γ n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hNonneg (x : ℝ) : 0 ≤ integrand x :=
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have hRegNonneg (n : ℕ) (x : ℝ) : 0 ≤ regularized n x :=
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
  have hMono (x : ℝ) : Monotone (fun n => ENNReal.ofReal (regularized n x)) := by
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.cos_le_one _))
      (by have := hγPos m; positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ (by positivity : 0 ≤ (γ m : ℝ)) (hγAnti hnm) 2))
  have hPoint (x : ℝ) :
      Tendsto (fun n => ENNReal.ofReal (regularized n x)) atTop (𝓝 (ENNReal.ofReal (integrand x))) := by
    by_cases hx : x = 0
    · simp [hx, regularized, integrand]
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    dsimp only [regularized, integrand]
    have hDen : Tendsto (fun n => x^2 + (γ n : ℝ)^2) atTop (𝓝 (x^2)) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
        (tendsto_const_nhds (x := x^2)).add (hγ.pow 2)
    exact (tendsto_const_nhds (x := 1 - Real.cos (t * x))).div hDen (pow_ne_zero 2 hx)
  have hLimitIntegral :=
    lintegral_tendsto_of_tendsto_of_monotone
      (μ := (volume : Measure ℝ))
      (f := fun n x => ENNReal.ofReal (regularized n x))
      (F := fun x => ENNReal.ofReal (integrand x))
      (fun _ => (by dsimp [regularized]; fun_prop : Measurable _).aemeasurable)
      (ae_of_all _ hMono) (ae_of_all _ hPoint)
  have hDerived : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s * |t|)) |t| 0 := by
    have hArg := ((hasDerivAt_id (0 : ℝ)).neg.mul_const |t|)
    simpa [Function.comp_def] using
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((Real.hasDerivAt_exp _).comp 0 hArg)
  have hγWithin : Tendsto (fun n => (γ n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ, Eventually.of_forall (fun n => (hγPos n).ne')⟩
  have hRealLimit :
      Tendsto (fun n => Real.pi * ((1 - Real.exp (-(γ n : ℝ) * |t|)) / (γ n : ℝ)))
        atTop (𝓝 (Real.pi * |t|)) := by
    simpa [slope_def_field] using (hDerived.tendsto_slope.comp hγWithin).const_mul Real.pi
  have hAsymptotic :
      Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (regularized n x)) atTop (𝓝 (ENNReal.ofReal (Real.pi * |t|))) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRealLimit).congr ?_
    intro n
    change ENNReal.ofReal (Real.pi * ((1 - Real.exp (-(γ n : ℝ) * |t|)) / (γ n : ℝ))) =
      ∫⁻ x, ENNReal.ofReal (regularized n x)
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_regularized_cauchy_deficit (hγPos n) t) (ae_of_all _ (hRegNonneg n)),
      integral_regularized_cauchy_deficit (hγPos n)]
    congr 1
    ring
  have hFin : (∫⁻ x, ENNReal.ofReal (integrand x)) = ENNReal.ofReal (Real.pi * |t|) :=
    tendsto_nhds_unique hLimitIntegral hAsymptotic
  have hMeas : Measurable integrand := by dsimp [integrand]; fun_prop
  constructor
  · apply (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable (ae_of_all _ hNonneg)).mp
    rw [hFin]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNonneg) hMeas.aestronglyMeasurable,
      hFin, ENNReal.toReal_ofReal (by positivity)]

/-- `universalityperturbation2`: the half-line form of the Cauchy
symbol, appropriate for even jump measures. -/
theorem integral_one_sub_cos_div_sq_Ioi (t : ℝ) :
    (∫ x : ℝ in Ioi 0, (1 - Real.cos (t * x)) / x^2) = Real.pi * |t| / 2 := by
  let f (x : ℝ) := (1 - Real.cos (t * x)) / x^2
  obtain ⟨hInt, hVal⟩ := integral_one_sub_cos_div_sq t
  have hSymm (x : ℝ) : f (-x) = f x := by simp [f, mul_neg]
  have hNeg : (∫ x in Iic 0, f x) = ∫ x in Ioi 0, f x := by
    simpa only [neg_zero, hSymm] using (integral_comp_neg_Ioi 0 f).symm
  change (∫ x, f x) = Real.pi * |t| at hVal
  rw [← integral_add_compl measurableSet_Ioi hInt, compl_Ioi, hNeg] at hVal
  change (∫ x in Ioi 0, f x) = _
  linarith

end LevyProbe
