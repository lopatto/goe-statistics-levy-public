module

public import Gaussian.SpectralCDFPoissonComparison

/-! The real pole transform has the same inverse-height bound from closed and open counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The real scalar resolvent has its explicit rational form at every positive height. -/
theorem spectralCauchyKernel_re_eq_at_real (z : ℂ) (x : ℝ) :
    (spectralCauchyKernel z x).re = (x-z.re)/((x-z.re)^2+z.im^2) := by
  rw [spectralCauchyKernel,Complex.inv_re,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_mul_neg,← pow_two,← pow_two]

private theorem spectralCauchyKernel_re_reflection (z : ℂ) (x : ℝ) :
    (spectralCauchyKernel z (2*z.re-x)).re = -(spectralCauchyKernel z x).re := by
  rw [spectralCauchyKernel_re_eq_at_real,spectralCauchyKernel_re_eq_at_real,
    show 2*z.re-x-z.re = -(x-z.re) by ring,neg_sq,neg_div]

private theorem spectralRealPositivePart_le {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    max 0 (spectralCauchyKernel z x).re ≤ (2*z.im)⁻¹ := by
  apply max_le (by positivity)
  rw [spectralCauchyKernel_re_eq_at_real,← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (x-z.re)^2+z.im^2) (by positivity : 0 < 2*z.im)).2
  nlinarith only [sq_nonneg (x-z.re-z.im)]

private theorem spectralRealPositivePart_level {z : ℂ} (hz : 0 < z.im)
    {t : ℝ} (ht : 0 < t) (hTop : t ≤ (2*z.im)⁻¹) :
    ∃ a b : ℝ, a ≤ b ∧ {x : ℝ | t ≤ max 0 (spectralCauchyKernel z x).re} = Icc a b := by
  let c := (2*t)⁻¹
  have hc : z.im ≤ c := by
    unfold c
    rw [← one_div,le_div_iff₀ (by positivity : 0 < 2*t)]
    have hTop' : t ≤ 1/(2*z.im) := by rw [one_div]; exact hTop
    have h := (le_div_iff₀ (by positivity : 0 < 2*z.im)).1 hTop'
    nlinarith only [h]
  have hRad : 0 ≤ c^2-z.im^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hc 2)
  let r := Real.sqrt (c^2-z.im^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨z.re+c-r,z.re+c+r,by linarith only [hr],?_⟩
  ext x
  let d := x-z.re
  have hDen : 0 < d^2+z.im^2 := by positivity
  have hEq : t*((d-c)^2-(c^2-z.im^2)) = t*(d^2+z.im^2)-d := by
    unfold c
    field_simp [ht.ne']
    <;> ring
  have hAbs : (d-c)^2 ≤ c^2-z.im^2 ↔ |d-c| ≤ r := by
    have h := sq_le_sq₀ (abs_nonneg (d-c)) hr
    rwa [sq_abs,show r^2 = c^2-z.im^2 from Real.sq_sqrt hRad] at h
  simp only [mem_ofPred_eq,le_max_iff,not_le_of_gt ht,false_or,spectralCauchyKernel_re_eq_at_real,mem_Icc]
  change t ≤ d/(d^2+z.im^2) ↔ z.re+c-r ≤ x ∧ x ≤ z.re+c+r
  have hMul (a : ℝ) : t*a ≤ 0 ↔ a ≤ 0 := by
    rw [← mul_zero t,mul_le_mul_iff_of_pos_left ht,mul_zero]
  rw [le_div_iff₀ hDen,← sub_nonpos,← hEq,hMul,sub_nonpos,hAbs,abs_le]
  unfold d
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

/-- Two-sided CDF control bounds the real difference at every positive
height. Each of the two real lobes contributes exactly one inverse-height unit. -/
theorem abs_re_spectralMeasureStieltjes_sub_le_of_CDF (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}
    (hClosed : ∀ E : ℝ, |μ.real (Iic E)-ν.real (Iic E)| ≤ δ)
    (hOpen : ∀ E : ℝ, |μ.real (Iio E)-ν.real (Iio E)| ≤ δ)
    {z : ℂ} (hz : 0 < z.im) :
    |(spectralMeasureStieltjes μ z).re-(spectralMeasureStieltjes ν z).re| ≤ 2*δ/z.im := by
  let f := fun x => max 0 (spectralCauchyKernel z x).re
  let g := fun x => max 0 (-(spectralCauchyKernel z x).re)
  let U := (2*z.im)⁻¹
  have hU : 0 ≤ U := by positivity
  have hC : Continuous (fun x => (spectralCauchyKernel z x).re) :=
    Complex.continuous_re.comp (continuous_spectralCauchyKernel hz)
  have hF : Measurable f := (continuous_const.max hC).measurable
  have hG : Measurable g := (continuous_const.max hC.neg).measurable
  have hRef (x : ℝ) : g x = f (2*z.re-x) := by unfold g f; rw [spectralCauchyKernel_re_reflection]
  have hfn (x : ℝ) : 0 ≤ f x := le_max_left _ _
  have hgn (x : ℝ) : 0 ≤ g x := le_max_left _ _
  have hf (x : ℝ) : f x ≤ U := spectralRealPositivePart_le hz x
  have hg (x : ℝ) : g x ≤ U := by rw [hRef]; exact hf (2*z.re-x)
  have hFL (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) U) :
      ∃ a b : ℝ, a ≤ b ∧ {x | t ≤ f x} = Icc a b := spectralRealPositivePart_level hz ht.1 ht.2
  have hGL (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) U) :
      ∃ a b : ℝ, a ≤ b ∧ {x | t ≤ g x} = Icc a b := by
    obtain ⟨a,b,hab,hEq⟩ := hFL t ht
    refine ⟨2*z.re-b,2*z.re-a,by linarith only [hab],?_⟩
    ext x
    have h := Set.ext_iff.mp hEq (2*z.re-x)
    simp only [mem_ofPred_eq,mem_Icc] at h ⊢
    rw [hRef,h]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hI (a b : ℝ) (hab : a ≤ b) := abs_measureReal_Icc_sub_le_of_CDF μ ν hClosed hOpen hab
  have h₁ := abs_integral_sub_le_of_interval_levelSets μ ν hF hU hfn hf hFL hI
  have h₂ := abs_integral_sub_le_of_interval_levelSets μ ν hG hU hgn hg hGL hI
  have hInt (σ : Measure ℝ) [IsFiniteMeasure σ] : (spectralMeasureStieltjes σ z).re =
      (∫ x, f x ∂σ)-(∫ x, g x ∂σ) := by
    have hIf := Integrable.of_bound hF.aestronglyMeasurable U (μ := σ)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hfn x)]; exact hf x)
    have hIg := Integrable.of_bound hG.aestronglyMeasurable U (μ := σ)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hgn x)]; exact hg x)
    have hRe : (∫ x, (spectralCauchyKernel z x).re ∂σ) = (spectralMeasureStieltjes σ z).re :=
      integral_re (integrable_spectralCauchyKernel σ hz)
    rw [← integral_sub hIf hIg,← hRe]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simpa only [f,g,max_comm (0 : ℝ)] using (max_zero_sub_max_neg_zero_eq_self (spectralCauchyKernel z x).re).symm
  rw [hInt μ,hInt ν,show (∫ x, f x ∂μ)-(∫ x, g x ∂μ)-((∫ x, f x ∂ν)-(∫ x, g x ∂ν)) =
    ((∫ x, f x ∂μ)-(∫ x, f x ∂ν))-((∫ x, g x ∂μ)-(∫ x, g x ∂ν)) by ring]
  exact ((abs_sub _ _).trans (add_le_add h₁ h₂)).trans_eq (by unfold U; field_simp [hz.ne'] <;> ring)

end LevyProbe
