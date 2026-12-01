module

public import Limiting.Sector
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-! The fractional-power representation by a compensated complex Laplace integral. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The elementary integral representation of one Laplace increment. -/
theorem one_sub_cexp_neg_mul_eq_integral (w : ℂ) (t : ℝ) :
    1 - Complex.exp (-(w * (t : ℂ))) =
      (w * (t : ℂ)) * ∫ u in Ioo (0 : ℝ) 1, Complex.exp (-(w * (t : ℂ) * (u : ℂ))) := by
  let a := w * (t : ℂ)
  by_cases ha : a = 0
  · change 1 - Complex.exp (-a) = a * _
    simp [ha]
  have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) (c := -a) (neg_ne_zero.mpr ha)
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)).symm] at h
  change 1 - Complex.exp (-a) = a * ∫ u in Ioo (0 : ℝ) 1, Complex.exp (-(a * (u : ℂ)))
  simp_rw [neg_mul] at h
  rw [h, div_neg, mul_neg, mul_div_cancel₀ _ ha]
  ring

/-- The increment vanishes at a linear rate at the origin, uniformly on the closed right half-plane. -/
theorem norm_one_sub_cexp_neg_mul_le {w : ℂ} (hw : 0 ≤ w.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - Complex.exp (-(w * (t : ℂ)))‖ ≤ min 2 (t * ‖w‖) := by
  have hExp (u : ℝ) (hu : 0 ≤ u) : ‖Complex.exp (-(w * (t : ℂ) * (u : ℂ)))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (mul_nonneg hw ht) hu
  apply le_min
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have h := hExp 1 zero_le_one
    simp only [Complex.ofReal_one, mul_one] at h
    linarith
  · rw [one_sub_cexp_neg_mul_eq_integral, norm_mul, norm_mul, Complex.norm_of_nonneg ht]
    have hI : ‖∫ u in Ioo (0 : ℝ) 1, Complex.exp (-(w * (t : ℂ) * (u : ℂ)))‖ ≤ 1 := by
      rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)),
        ← intervalIntegral.integral_of_le zero_le_one]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := 1) (f := fun u => Complex.exp (-(w * (t : ℂ) * (u : ℂ))))
      simpa using h (fun u hu => hExp u (by simpa using hu.1.le))
    calc
      _ ≤ (‖w‖ * t) * 1 := mul_le_mul_of_nonneg_left hI (mul_nonneg (norm_nonneg _) ht)
      _ = _ := by ring

private def fractionalLaplaceIncrement (p : ℝ) (w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((t ^ (-1 - p) : ℝ) : ℂ) * (1 - Complex.exp (-(w * (t : ℂ))))

def fractionalIncrementMajorant (p a t : ℝ) : ℝ :=
  t ^ (-1 - p) * min 2 (a * t)

private theorem integrableOn_fractionalIncrementMajorant {p : ℝ} (hp : 0 < p)
    (hp₁ : p < 1) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fractionalIncrementMajorant p a) (Ioi 0) := by
  let f := fractionalIncrementMajorant p a
  have hf : Measurable f := by unfold f fractionalIncrementMajorant; fun_prop
  have hSmall : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioc (0 : ℝ) 1) := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    exact hi.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hBig : IntegrableOn (fun t : ℝ => t ^ (-1 - p)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hSmallF : IntegrableOn f (Ioc (0 : ℝ) 1) := by
    refine (hSmall.const_mul a).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hPos : 0 < t := ht.1
    have hR : t ^ (-1 - p) * t = t ^ (-p) := by
      calc
        _ = t ^ (-1 - p) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hPos]; congr 1; ring
    unfold f fractionalIncrementMajorant
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hPos.le _)
      (le_min (by norm_num) (mul_nonneg ha hPos.le)))]
    calc
      _ ≤ t ^ (-1 - p) * (a * t) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hPos.le _)
      _ = a * t ^ (-p) := by rw [← hR]; ring
  have hBigF : IntegrableOn f (Ioi (1 : ℝ)) := by
    refine (hBig.const_mul (2 : ℝ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := zero_le_one.trans ht.le
    unfold f fractionalIncrementMajorant
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht₀ _)
      (le_min (by norm_num) (mul_nonneg ha ht₀))), mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg ht₀ _)
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using hSmallF.union hBigF

private theorem integral_fractionalIncrementMajorant_scale {p a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), fractionalIncrementMajorant p a t) =
      a ^ p * ∫ t in Ioi (0 : ℝ), fractionalIncrementMajorant p 1 t := by
  let f := fractionalIncrementMajorant p 1
  have hStep : (∫ t in Ioi (0 : ℝ), fractionalIncrementMajorant p a t) =
      a ^ (1 + p) * ∫ t in Ioi (0 : ℝ), f (a * t) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht₀ : 0 < t := ht
    change t ^ (-1 - p) * min 2 (a * t) =
      a ^ (1 + p) * ((a * t) ^ (-1 - p) * min 2 (1 * (a * t)))
    rw [one_mul, ← mul_assoc, Real.mul_rpow ha.le ht₀.le,
      ← mul_assoc, ← Real.rpow_add ha, show 1 + p + (-1 - p) = 0 by ring, Real.rpow_zero, one_mul]
  rw [hStep, integral_comp_mul_left_Ioi f 0 ha, mul_zero, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_neg_one, ← Real.rpow_add ha, show 1 + p + -1 = p by ring]

/-- The nonnegative constant from the absolute integral of a Laplace increment. -/
def fractionalIncrementConstant (p : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), fractionalIncrementMajorant p 1 t

theorem fractionalIncrementConstant_nonneg (p : ℝ) : 0 ≤ fractionalIncrementConstant p := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have ht₀ : 0 ≤ t := (show 0 < t from ht).le
  exact mul_nonneg (Real.rpow_nonneg ht₀ _) (le_min (by norm_num) (mul_nonneg zero_le_one ht₀))

/-- Absolute integrability of the compensated transform on the closed right half-plane. -/
theorem integrableOn_fractionalLaplaceIncrement {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {w : ℂ} (hw : 0 ≤ w.re) :
    IntegrableOn (fun t : ℝ => ((t ^ (-1 - p) : ℝ) : ℂ) *
      (1 - Complex.exp (-(w * (t : ℂ))))) (Ioi 0) := by
  let f (t : ℝ) := ((t ^ (-1 - p) : ℝ) : ℂ) * (1 - Complex.exp (-(w * (t : ℂ))))
  have hf : Measurable f := by unfold f; fun_prop
  refine (integrableOn_fractionalIncrementMajorant hp hp₁ (norm_nonneg w)).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 ≤ t := (show 0 < t from ht).le
  unfold fractionalIncrementMajorant
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht₀ _), mul_comm ‖w‖ t]
  exact mul_le_mul_of_nonneg_left (norm_one_sub_cexp_neg_mul_le hw ht₀) (Real.rpow_nonneg ht₀ _)

/-- The absolute integral scales with the fractional power of the argument. -/
theorem integral_norm_fractionalLaplaceIncrement_le {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {w : ℂ} (hw : 0 ≤ w.re) :
    (∫ t in Ioi (0 : ℝ), ‖((t ^ (-1 - p) : ℝ) : ℂ) *
      (1 - Complex.exp (-(w * (t : ℂ))))‖) ≤
        ‖w‖ ^ p * fractionalIncrementConstant p := by
  by_cases hz : w = 0
  · simp [hz, Real.zero_rpow hp.ne']
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), fractionalIncrementMajorant p ‖w‖ t := by
      refine integral_mono_ae (integrableOn_fractionalLaplaceIncrement hp hp₁ hw).norm
        (integrableOn_fractionalIncrementMajorant hp hp₁ (norm_nonneg w)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht₀ : 0 ≤ t := (show 0 < t from ht).le
      unfold fractionalIncrementMajorant
      rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht₀ _), mul_comm ‖w‖ t]
      exact mul_le_mul_of_nonneg_left (norm_one_sub_cexp_neg_mul_le hw ht₀) (Real.rpow_nonneg ht₀ _)
    _ = _ := by
      exact integral_fractionalIncrementMajorant_scale (norm_pos_iff.mpr hz)

private theorem hasDerivAt_fractionalLaplaceIncrement {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (fractionalLaplaceIncrement p)
      ((Real.Gamma (1 - p) : ℂ) * w ^ ((p - 1 : ℝ) : ℂ)) w := by
  let F (v : ℂ) (t : ℝ) := ((t ^ (-1 - p) : ℝ) : ℂ) * (1 - Complex.exp (-(v * (t : ℂ))))
  let F' (v : ℂ) (t : ℝ) := ((t ^ (-p) : ℝ) : ℂ) * Complex.exp (-(v * (t : ℂ)))
  let a := w.re / 2
  have ha : 0 < a := half_pos hw
  have hS : {v : ℂ | a < v.re} ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show a < w.re by dsimp [a]; linarith)
  let B (t : ℝ) := t ^ (-p) * Real.exp (-(a * t))
  have hB : IntegrableOn B (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -p) (by linarith) zero_lt_one ha
    simpa only [B, Real.rpow_one, neg_mul] using h
  have hD (v : ℂ) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => F u t) (F' v t) v := by
    have h := ((hasDerivAt_const v (1 : ℂ)).sub (((hasDerivAt_id v).mul_const (t : ℂ)).neg.cexp)).const_mul
      ((t ^ (-1 - p) : ℝ) : ℂ)
    have hR : t ^ (-1 - p) * t = t ^ (-p) := by
      calc
        _ = t ^ (-1 - p) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring
    refine h.congr_deriv ?_
    change ((t ^ (-1 - p) : ℝ) : ℂ) * (0 - Complex.exp (-(v * (t : ℂ))) * (-(1 * (t : ℂ)))) = _
    unfold F'
    have hrC : ((t ^ (-1 - p) : ℝ) : ℂ) * (t : ℂ) = ((t ^ (-p) : ℝ) : ℂ) := by exact_mod_cast hR
    calc
      _ = (((t ^ (-1 - p) : ℝ) : ℂ) * (t : ℂ)) * Complex.exp (-(v * (t : ℂ))) := by ring
      _ = _ := by rw [hrC]
  have hMeas (v : ℂ) : Measurable (F v) := by unfold F; fun_prop
  have hMeas' : Measurable (F' w) := by unfold F'; fun_prop
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (s := {v : ℂ | a < v.re}) (F := F) (F' := F') (bound := B) hS
    (Eventually.of_forall fun v => (hMeas v).aestronglyMeasurable)
    (integrableOn_fractionalLaplaceIncrement hp hp₁ hw.le) hMeas'.aestronglyMeasurable
    ?_ hB ?_).2
  · have hG := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
      (s := ((1 - p : ℝ) : ℂ)) (z := w) (by simpa using (show 0 < 1 - p by linarith)) hw
    have hExp : ((1 - p : ℝ) : ℂ) - 1 = ((-p : ℝ) : ℂ) := by push_cast; ring
    have hExp' : -((1 - p : ℝ) : ℂ) = ((p - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.Gamma_ofReal, hExp, hExp'] at hG
    have hEq : (∫ t in Ioi (0 : ℝ), F' w t) = (Real.Gamma (1 - p) : ℂ) * w ^ ((p - 1 : ℝ) : ℂ) := by
      rw [← hG]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change ((t ^ (-p) : ℝ) : ℂ) * Complex.exp (-(w * (t : ℂ))) =
        (t : ℂ) ^ ((-p : ℝ) : ℂ) * Complex.exp (-(w * (t : ℂ)))
      rw [← Complex.ofReal_cpow ht.le]
    rw [hEq] at h
    exact h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v hv
    have ht₀ : 0 ≤ t := ht.le
    unfold F' B
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht₀ _), Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hv.le ht₀))) (Real.rpow_nonneg ht₀ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht v _ using hD v t ht

private theorem fractionalLaplaceIncrement_scale (p : ℝ) {a : ℝ} (ha : 0 < a) (w : ℂ) :
    fractionalLaplaceIncrement p ((a : ℂ) * w) = ((a ^ p : ℝ) : ℂ) * fractionalLaplaceIncrement p w := by
  let f (t : ℝ) := ((t ^ (-1 - p) : ℝ) : ℂ) * (1 - Complex.exp (-(w * (t : ℂ))))
  have hStep : fractionalLaplaceIncrement p ((a : ℂ) * w) =
      ((a ^ (1 + p) : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), f (a * t) := by
    unfold fractionalLaplaceIncrement
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht₀ : 0 < t := ht
    have hW : (a : ℂ) * w * (t : ℂ) = w * ((a * t : ℝ) : ℂ) := by push_cast; ring
    dsimp only [f]
    rw [hW, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_rpow ha.le ht₀.le,
      ← mul_assoc, ← Real.rpow_add ha, show 1 + p + (-1 - p) = 0 by ring, Real.rpow_zero, one_mul]
  calc
    _ = ((a ^ (1 + p) : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), f (a * t) := hStep
    _ = _ := by
      rw [integral_comp_mul_left_Ioi f 0 ha, mul_zero, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_neg_one, ← Real.rpow_add ha, show 1 + p + -1 = p by ring]
      rfl

/-- `stablepolar`: the compensated complex Laplace transform of a fractional power. -/
theorem integral_fractional_laplace_increment {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {w : ℂ} (hw : 0 < w.re) :
    (∫ t in Ioi (0 : ℝ), ((t ^ (-1 - p) : ℝ) : ℂ) * (1 - Complex.exp (-(w * (t : ℂ))))) =
      ((Real.Gamma (1 - p) : ℂ) / (p : ℂ)) * w ^ (p : ℂ) := by
  let γ : ℂ := Real.Gamma (1 - p)
  let f := fractionalLaplaceIncrement p
  let g (u : ℂ) := γ / (p : ℂ) * u ^ (p : ℂ)
  let D (u : ℂ) := f u - g u
  let S : Set ℂ := {u | 0 < u.re}
  have hOpen : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hConv : IsPreconnected S := (convex_halfSpace_re_gt 0).isPreconnected
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hDG (u : ℂ) (hu : u ∈ S) : HasDerivAt g (γ * u ^ ((p - 1 : ℝ) : ℂ)) u := by
    have hSlit : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inl hu)
    have h := (Complex.hasStrictDerivAt_cpow_const (c := (p : ℂ)) hSlit).hasDerivAt.const_mul (γ / (p : ℂ))
    refine h.congr_deriv ?_
    have hExp : (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hExp, ← mul_assoc, div_mul_cancel₀ _ hpC]
  have hD (u : ℂ) (hu : u ∈ S) : HasDerivAt D 0 u := by
    have h := (hasDerivAt_fractionalLaplaceIncrement hp hp₁ hu).sub (hDG u hu)
    change HasDerivAt (f - g) 0 u
    simpa only [f, γ, sub_self] using h
  have hConst {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : D x = D y :=
    hOpen.is_const_of_deriv_eq_zero hConv (fun u hu => (hD u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hD u hu).deriv) hx hy
  have hOne : (1 : ℂ) ∈ S := by simp [S]
  have hTwo : (2 : ℂ) ∈ S := by simp [S]
  let k : ℂ := ((2 : ℝ) ^ p : ℝ)
  have hFscale : f 2 = k * f 1 := by
    simpa [f, k] using fractionalLaplaceIncrement_scale p (a := 2) (by norm_num) 1
  have hGscale : g 2 = k * g 1 := by
    unfold g k
    rw [Complex.one_cpow, mul_one]
    have hPow : (2 : ℂ) ^ (p : ℂ) = (((2 : ℝ) ^ p : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by norm_num : 0 ≤ (2 : ℝ))]
      norm_cast
    rw [hPow, mul_comm]
  have hScaled : D 2 = k * D 1 := by unfold D; rw [hFscale, hGscale, mul_sub]
  have hk : k - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    intro h
    have hc := congrArg Complex.re h
    change (2 : ℝ) ^ p = 1 at hc
    exact (ne_of_gt (Real.one_lt_rpow (by norm_num) hp)) hc
  have hSeed : D 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hk
    linear_combination hConst hTwo hOne - hScaled
  have h := hConst hw hOne
  rw [hSeed] at h
  exact sub_eq_zero.mp h

end LevyProbe
