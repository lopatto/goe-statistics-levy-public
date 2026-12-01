module

public import Limiting.Sector
import Mathlib.Analysis.Calculus.MeanValue

/-! Radial moment estimates with linear and fractional damping. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- Radial kernel with independent linear and fractional damping coefficients. -/
def dampedMomentKernel (β q : ℝ) (h x : ℂ) (t : ℝ) : ℂ :=
  ((t ^ (q - 1) : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * h - ((t ^ β : ℝ) : ℂ) * x)

/-- Common radial integral for the scalar, angular, and fixed-point operators. -/
def dampedMomentIntegral (β q : ℝ) (h x : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), dampedMomentKernel β q h x t

theorem measurable_dampedMomentKernel (β q : ℝ) :
    Measurable (fun v : (ℂ × ℂ) × ℝ => dampedMomentKernel β q v.1.1 v.1.2 v.2) := by
  unfold dampedMomentKernel
  fun_prop

private theorem measurable_dampedMomentKernel_right (β q : ℝ) (h x : ℂ) :
    Measurable (dampedMomentKernel β q h x) := by
  have hPair : Measurable (fun t : ℝ => ((h, x), t)) := measurable_const.prodMk measurable_id
  exact (measurable_dampedMomentKernel β q).comp hPair

theorem norm_dampedMomentKernel {β q t : ℝ} (ht : 0 ≤ t) (h x : ℂ) :
    ‖dampedMomentKernel β q h x t‖ = t ^ (q - 1) * Real.exp (-(t * h.re) - t ^ β * x.re) := by
  rw [dampedMomentKernel, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht _),
    Complex.norm_exp, Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

private theorem norm_dampedMomentKernel_le_linear {β q t b : ℝ} (ht : 0 ≤ t)
    {h x : ℂ} (hb : b ≤ h.re) (hx : 0 ≤ x.re) :
    ‖dampedMomentKernel β q h x t‖ ≤ t ^ (q - 1) * Real.exp (-(b * t)) := by
  rw [norm_dampedMomentKernel ht]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht _)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hb ht
  have h₂ := mul_nonneg (Real.rpow_nonneg ht β) hx
  linarith [mul_comm b t]

private theorem norm_dampedMomentKernel_le_fractional {β q t a : ℝ} (ht : 0 ≤ t)
    {h x : ℂ} (hh : 0 ≤ h.re) (ha : a ≤ x.re) :
    ‖dampedMomentKernel β q h x t‖ ≤ t ^ (q - 1) * Real.exp (-(a * t ^ β)) := by
  rw [norm_dampedMomentKernel ht]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht _)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_nonneg ht hh
  have h₂ := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg ht β)
  linarith [mul_comm a (t ^ β)]

theorem integrableOn_dampedMomentKernel {β q : ℝ} (hβ : 0 < β) (hq : 0 < q)
    {h x : ℂ} (hh : 0 ≤ h.re) (hx : 0 ≤ x.re) (hpos : 0 < h.re ∨ 0 < x.re) :
    IntegrableOn (dampedMomentKernel β q h x) (Ioi 0) := by
  have hM := measurable_dampedMomentKernel_right β q h x
  rcases hpos with hpos | hpos
  · have hB : IntegrableOn (fun t : ℝ => t ^ (q - 1) * Real.exp (-(h.re * t))) (Ioi 0) := by
      simpa only [Real.rpow_one, neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1) (by linarith) zero_lt_one hpos)
    refine hB.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_dampedMomentKernel_le_linear (mem_Ioi.mp ht).le le_rfl hx
  · have hB : IntegrableOn (fun t : ℝ => t ^ (q - 1) * Real.exp (-(x.re * t ^ β))) (Ioi 0) := by
      simpa only [neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := q - 1) (by linarith) hβ hpos)
    refine hB.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_dampedMomentKernel_le_fractional (mem_Ioi.mp ht).le hh le_rfl

/-- Linear damping gives the Gamma-integral bound at every positive height. -/
theorem norm_dampedMomentIntegral_le_linear {β q b : ℝ} (hq : 0 < q) (hb : 0 < b)
    {h x : ℂ} (hh : b ≤ h.re) (hx : 0 ≤ x.re) :
    ‖dampedMomentIntegral β q h x‖ ≤ b ^ (-q) * Real.Gamma q := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hM := measurable_dampedMomentKernel_right β q h x
  have hB : IntegrableOn (fun t : ℝ => t ^ (q - 1) * Real.exp (-(b * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1) (by linarith) zero_lt_one hb)
  have hAE : ∀ᵐ t ∂ν,
      ‖dampedMomentKernel β q h x t‖ ≤ t ^ (q - 1) * Real.exp (-(b * t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact norm_dampedMomentKernel_le_linear (mem_Ioi.mp ht).le hh hx
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-(b * t)) :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono_ae ((hB.mono' hM.aestronglyMeasurable hAE).norm) hB hAE)
    _ = _ := by rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hq hb, one_div, Real.inv_rpow hb.le,
      Real.rpow_neg hb.le]

/-- A positive fractional rate gives an integrable uniform majorant at zero height as well. -/
theorem norm_dampedMomentIntegral_le_fractional {β q a : ℝ} (hβ : 0 < β) (hq : 0 < q)
    (ha : 0 < a) {h x : ℂ} (hh : 0 ≤ h.re) (hx : a ≤ x.re) :
    ‖dampedMomentIntegral β q h x‖ ≤
      ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-(a * t ^ β)) := by
  have hK := integrableOn_dampedMomentKernel hβ hq hh (ha.le.trans hx) (Or.inr (ha.trans_le hx))
  have hB : IntegrableOn (fun t : ℝ => t ^ (q - 1) * Real.exp (-(a * t ^ β))) (Ioi 0) := by
    simpa only [neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := q - 1) (by linarith) hβ ha)
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae hK.norm hB ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_dampedMomentKernel_le_fractional (mem_Ioi.mp ht).le hh hx

/-- An exponential difference is controlled by a common bound on the real parts. -/
theorem norm_cexp_sub_le_of_re_le {c : ℝ} {x y : ℂ} (hx : x.re ≤ c) (hy : y.re ≤ c) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp c * ‖x - y‖ := by
  let S := {z : ℂ | z.re ≤ c}
  have hS : Convex ℝ S := convex_halfSpace_le (Complex.reCLM : ℂ →ₗ[ℝ] ℝ).isLinear c
  exact hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz) hy hx

private theorem norm_dampedMomentKernel_sub_le {β q t a : ℝ} (ht : 0 < t)
    {h x y : ℂ} (hh : 0 ≤ h.re) (hx : a ≤ x.re) (hy : a ≤ y.re) :
    ‖dampedMomentKernel β q h x t - dampedMomentKernel β q h y t‖ ≤
      (t ^ (q + β - 1) * Real.exp (-(a * t ^ β))) * ‖x - y‖ := by
  let m := t ^ β
  have hm : 0 ≤ m := Real.rpow_nonneg ht.le _
  have hTx : (-(m : ℂ) * x).re ≤ -(a * m) := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx hm]
  have hTy : (-(m : ℂ) * y).re ≤ -(a * m) := by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left hy hm]
  have hE := norm_cexp_sub_le_of_re_le hTx hTy
  rw [← mul_sub, norm_mul, norm_neg, Complex.norm_of_nonneg hm] at hE
  have hDamp : ‖Complex.exp (-(t : ℂ) * h)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    exact neg_nonpos.mpr (mul_nonneg ht.le hh)
  have hSep (z : ℂ) : Complex.exp (-(t : ℂ) * h - ((t ^ β : ℝ) : ℂ) * z) =
      Complex.exp (-(t : ℂ) * h) * Complex.exp (-(m : ℂ) * z) := by
    simp only [sub_eq_add_neg, Complex.exp_add, m, neg_mul]
  unfold dampedMomentKernel
  rw [← mul_sub, hSep x, hSep y,
    ← mul_sub, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have htq : 0 ≤ t ^ (q - 1) := Real.rpow_nonneg ht.le _
  calc
    _ ≤ t ^ (q - 1) * (1 * (Real.exp (-(a * m)) * (m * ‖x - y‖))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hDamp hE (norm_nonneg _) zero_le_one) htq
    _ = _ := by
      rw [show q + β - 1 = (q - 1) + β by ring, Real.rpow_add ht]
      unfold m
      ring

/-- The common radial Lipschitz bound on a uniformly positive fractional damping half-plane. -/
theorem norm_dampedMomentIntegral_sub_le {β q a : ℝ} (hβ : 0 < β) (hq : 0 < q) (ha : 0 < a)
    {h x y : ℂ} (hh : 0 ≤ h.re) (hx : a ≤ x.re) (hy : a ≤ y.re) :
    ‖dampedMomentIntegral β q h x - dampedMomentIntegral β q h y‖ ≤
      (∫ t in Ioi (0 : ℝ), t ^ (q + β - 1) * Real.exp (-(a * t ^ β))) * ‖x - y‖ := by
  have hx' := integrableOn_dampedMomentKernel hβ hq hh (ha.le.trans hx) (Or.inr (ha.trans_le hx))
  have hy' := integrableOn_dampedMomentKernel hβ hq hh (ha.le.trans hy) (Or.inr (ha.trans_le hy))
  have hB : IntegrableOn (fun t : ℝ => t ^ (q + β - 1) * Real.exp (-(a * t ^ β))) (Ioi 0) := by
    simpa only [neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := q + β - 1) (by linarith) hβ ha)
  unfold dampedMomentIntegral
  rw [← integral_sub hx' hy', ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_ae (hx'.sub hy').norm (hB.mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_dampedMomentKernel_sub_le (mem_Ioi.mp ht) hh hx hy

end LevyProbe
