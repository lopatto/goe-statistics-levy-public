module

public import Limiting.Sector
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-! The Gamma–Laplace transform for the inverse moment of a damped denominator. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- A measurable complex denominator with positive damping admits the Gamma–Laplace
formula under expectation. The two iterated integrals are justified by a single product bound. -/
theorem integral_inversePower_eq_gammaLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → ℂ} (hD : Measurable D)
    {η q : ℝ} (hη : 0 < η) (hq : 0 < q) (hRe : ∀ᵐ x ∂μ, η ≤ (D x).re) :
    (∫ x, (D x) ^ ((-q : ℝ) : ℂ) ∂μ) =
      (Real.Gamma q : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), ((t ^ (q - 1) : ℝ) : ℂ) *
        ∫ x, Complex.exp (-(D x * (t : ℂ))) ∂μ := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (x : Ω) (t : ℝ) := ((t ^ (q - 1) : ℝ) : ℂ) * Complex.exp (-(D x * (t : ℂ)))
  let bound (t : ℝ) := t ^ (q - 1) * Real.exp (-(η * t))
  have hB : Integrable bound ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1)
      (by linarith) zero_lt_one hη
    simpa only [bound, ν, IntegrableOn, Real.rpow_one, neg_mul] using h
  have hFmeas : Measurable (uncurry F) := by
    unfold uncurry F
    fun_prop
  have hSet : MeasurableSet {v : Ω × ℝ | η ≤ (D v.1).re ∧ 0 < v.2} :=
    (measurableSet_Ici.preimage ((Complex.measurable_re.comp hD).comp measurable_fst)).inter
      (measurableSet_Ioi.preimage measurable_snd)
  have hF : Integrable (uncurry F) (μ.prod ν) := by
    refine (hB.comp_snd μ).mono' hFmeas.aestronglyMeasurable ?_
    have hAE : ∀ᵐ v ∂μ.prod ν, η ≤ (D v.1).re ∧ 0 < v.2 :=
      (Measure.ae_prod_iff_ae_ae hSet).mpr (hRe.mono fun x hx =>
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ⟨hx, ht⟩)
    filter_upwards [hAE] with v hv
    change ‖F v.1 v.2‖ ≤ bound v.2
    unfold F bound
    have ht := Real.rpow_nonneg hv.2.le (q - 1)
    rw [norm_mul, Complex.norm_of_nonneg ht, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hv.1 hv.2.le))) ht
  have hγ : (Real.Gamma q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hq).ne'
  have hOne (x : Ω) (hx : η ≤ (D x).re) :
      (∫ t, F x t ∂ν) = (Real.Gamma q : ℂ) * (D x) ^ ((-q : ℝ) : ℂ) := by
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
      (s := (q : ℂ)) (z := D x) (by simpa using hq) (hη.trans_le hx)
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_neg] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hqc : (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) := by push_cast; rfl
    simp only [F, hqc, Complex.ofReal_cpow ht.le]
  calc
    (∫ x, (D x) ^ ((-q : ℝ) : ℂ) ∂μ) = (Real.Gamma q : ℂ)⁻¹ * ∫ x, ∫ t, F x t ∂ν ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hRe] with x hx
      rw [hOne x hx, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]
    _ = (Real.Gamma q : ℂ)⁻¹ * ∫ t, ∫ x, F x t ∂μ ∂ν := by
      rw [integral_integral_swap hF]
    _ = _ := by
      simp_rw [F, integral_const_mul]
      rfl

end LevyProbe
