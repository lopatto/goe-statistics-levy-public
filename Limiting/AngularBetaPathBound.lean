module

public import Limiting.AngularBetaOperator
public import Limiting.AngularBetaSingularity
public import Limiting.AngularWeightedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! Bounds for the value increment along the reflected beta interpolation. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The reflected convex combination stays on the closed angular segment. -/
theorem angularBetaArgument_mem_unit {x v l : ℝ} (hx : x ∈ Icc 0 1)
    (hv : v ∈ Icc 0 1) (hl : l ∈ Icc 0 1) : angularBetaArgument x v l ∈ Icc 0 1 := by
  have h₀ : 0 ≤ 1-l := sub_nonneg.mpr hl.2
  have h₁ : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  refine ⟨add_nonneg (mul_nonneg h₀ hv.1) (mul_nonneg hl.1 h₁),?_⟩
  have htL := mul_le_mul_of_nonneg_left hv.2 h₀
  have htR := mul_le_mul_of_nonneg_left (show 1-x ≤ 1 by linarith [hx.1]) hl.1
  unfold angularBetaArgument
  linarith

private theorem angularProfileValue_sub_eq_integral {r : ℝ} (hr₁ : r < 1)
    (F : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁) {v y : ℝ}
    (hv : v ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    F.1 (clampAngularSegment y)-F.1 (clampAngularSegment v) = ∫ w in v..y, angularUnweight r F.2 w := by
  let a : AngularSegment := ⟨v,hv⟩
  let b : AngularSegment := ⟨y,hy⟩
  have hCompat := ((mem_angularWeightedGraphSpace_iff hr₁ F).1 hF).1
  change F.1 (clampAngularSegment (b : ℝ))-F.1 (clampAngularSegment (a : ℝ)) = _
  rw [clampAngularSegment_coe,clampAngularSegment_coe,hCompat b,hCompat a,
    angularWeightedPrimitive_apply,angularWeightedPrimitive_apply]
  have hEq := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_angularUnweight hr₁ F.2 0 v) (intervalIntegrable_angularUnweight hr₁ F.2 v y)
  change (_ + ∫ w in (0:ℝ)..y, angularUnweight r F.2 w) -
    (_ + ∫ w in (0:ℝ)..v, angularUnweight r F.2 w) = _
  rw [← hEq]
  abel

private theorem norm_angularProfileValue_sub_le_betaPath {r : ℝ} (hr₁ : r < 1)
    (F : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁) {x v l : ℝ}
    (hx : x ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hl : l ∈ Icc 0 1) :
    ‖F.1 (clampAngularSegment v)-F.1 (clampAngularSegment (angularBetaArgument x v l))‖ ≤
      ‖F‖*(∫ t in Ioc (0:ℝ) l, angularCenterWeight (angularBetaArgument x v t)^(-r)) := by
  let f := angularUnweight r F.2
  let d := 1-x-v
  have hD (t : ℝ) : d*t+v = angularBetaArgument x v t := by unfold d angularBetaArgument; ring
  have hd₁ : |d| ≤ 1 := abs_le.mpr ⟨by dsimp only [d]; linarith [hx.2,hv.2],by dsimp only [d]; linarith [hx.1,hv.1]⟩
  rw [norm_sub_rev,angularProfileValue_sub_eq_integral hr₁ F hF hv (angularBetaArgument_mem_unit hx hv hl)]
  have hI : (∫ w in v..angularBetaArgument x v l, f w) =
      d • ∫ t in (0:ℝ)..l, f (angularBetaArgument x v t) := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := l) f d v
    simp only [mul_zero,zero_add,hD] at h
    exact h.symm
  rw [hI,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hd₁).trans ?_
  let U (t : ℝ) := angularCenterWeight (angularBetaArgument x v t)^(-r)
  have hU : IntervalIntegrable U volume 0 l := by
    by_cases hd : d = 0
    · have hEq (t : ℝ) : U t = (angularCenterWeight v)^(-r) := by unfold U; rw [← hD,hd,zero_mul,zero_add]
      have hFun : U = fun _ => (angularCenterWeight v)^(-r) := funext hEq
      rw [hFun]
      exact intervalIntegrable_const
    · have hInt := intervalIntegrable_abs_affine_neg_rpow (r := r) hr₁ 0 l (2*v-1)
        (d := 2*d) (mul_ne_zero (by norm_num) hd)
      have hEq (t : ℝ) : U t = |(2*v-1)+(2*d)*t|^(-r) := by
        unfold U angularCenterWeight
        rw [← hD]
        congr 2
        ring
      have hFun : U = fun t => |(2*v-1)+(2*d)*t|^(-r) := funext hEq
      rw [hFun]
      exact hInt
  have hM : Measurable (fun t => f (angularBetaArgument x v t)) := by
    have hA : Measurable (angularBetaArgument x v) := by unfold angularBetaArgument; fun_prop
    exact (measurable_angularUnweight r F.2).comp hA
  have hBound (t : ℝ) : ‖f (angularBetaArgument x v t)‖ ≤ ‖F‖*U t := by
    have hU₀ : 0 ≤ U t := Real.rpow_nonneg (abs_nonneg _) _
    change ‖((U t : ℝ) : ℂ) * F.2 (clampAngularSegment (angularBetaArgument x v t))‖ ≤ _
    rw [norm_mul,Complex.norm_of_nonneg hU₀,mul_comm ‖F‖]
    exact mul_le_mul_of_nonneg_left ((F.2.norm_coe_le_norm _).trans (le_max_right _ _)) hU₀
  have hInt : Integrable (fun t => f (angularBetaArgument x v t)) (volume.restrict (Ioc (0:ℝ) l)) :=
    (hU.1.const_mul ‖F‖).mono' hM.aestronglyMeasurable (ae_of_all _ hBound)
  rw [intervalIntegral.integral_of_le hl.1]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hInt.norm (hU.1.const_mul ‖F‖) hBound).trans_eq (integral_const_mul _ _))

/-- The uniform beta-weighted inverse power bound for a singularity in the middle half. -/
def angularBetaPathCap (β r : ℝ) : ℝ :=
  ((1/8 : ℝ)^(β-1))^2*(2/(1-r)) + (1/8 : ℝ)^(-r)*∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v

theorem angularBetaPathCap_nonneg {β r : ℝ} (hr₁ : r < 1) : 0 ≤ angularBetaPathCap β r := by
  unfold angularBetaPathCap
  exact add_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_two (sub_nonneg.mpr hr₁.le)))
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (setIntegral_nonneg measurableSet_Ioo fun _ hv => angularBetaWeight_nonneg hv))

private theorem integrableOn_betaWeight_mul_path_neg_rpow {β r x t : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (hx : x ∈ Icc 0 1)
    (ht : t ∈ Icc 0 (1/4)) :
    IntegrableOn (fun v => angularBetaWeight β β v*angularCenterWeight (angularBetaArgument x v t)^(-r)) (Ioo (0:ℝ) 1) ∧
    (∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v*angularCenterWeight (angularBetaArgument x v t)^(-r)) ≤
      angularBetaPathCap β r := by
  let c := (1/2-t*(1-x))/(1-t)
  let a := 2*(1-t)
  have h1 : 0 < 1-t := by linarith [ht.2]
  have ha : 0 < a := mul_pos zero_lt_two h1
  have ha₁ : 1 ≤ a := by dsimp only [a]; linarith [ht.2]
  have hTx : 0 ≤ t*(1-x) := mul_nonneg ht.1 (sub_nonneg.mpr hx.2)
  have hTx' : t*(1-x) ≤ t := mul_le_of_le_one_right ht.1 (by linarith [hx.1])
  have hc : c ∈ Icc (1/4) (3/4) := by
    constructor
    · change (1/4:ℝ) ≤ (1/2-t*(1-x))/(1-t)
      exact (le_div_iff₀ h1).2 (by linarith [ht.2])
    · change (1/2-t*(1-x))/(1-t) ≤ (3/4:ℝ)
      exact (div_le_iff₀ h1).2 (by linarith [ht.2])
  have hEq (v : ℝ) : angularCenterWeight (angularBetaArgument x v t)^(-r) = a^(-r)*|v-c|^(-r) := by
    have hAffine : 2*angularBetaArgument x v t-1 = a*(v-c) := by
      unfold angularBetaArgument a c
      field_simp [h1.ne']
      ring
    rw [angularCenterWeight,hAffine,abs_mul,abs_of_nonneg ha.le,Real.mul_rpow ha.le (abs_nonneg _)]
  have hAff (v : ℝ) : angularBetaWeight β β v*angularCenterWeight (angularBetaArgument x v t)^(-r) =
      a^(-r)*(angularBetaWeight β β v*|v-c|^(-r)) := by rw [hEq]; ring
  obtain ⟨hI,hC⟩ := integrableOn_betaWeight_mul_shiftedAbs_neg_rpow hβ hβ₁ hr hr₁ hc
  have hC' : (∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v*|v-c|^(-r)) ≤ angularBetaPathCap β r := hC
  simp_rw [hAff]
  refine ⟨hI.const_mul _,?_⟩
  rw [integral_const_mul]
  have hS : a^(-r) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_nonpos zero_lt_one ha₁ (neg_nonpos.mpr hr.le)
    simpa only [Real.one_rpow] using h
  exact (mul_le_mul_of_nonneg_left hC' (Real.rpow_nonneg ha.le _)).trans
    (mul_le_of_le_one_left (angularBetaPathCap_nonneg hr₁) hS)

/-- The weighted average of the absolute path increment is linear in the
small interpolation parameter. This keeps the beta singularity integrable. -/
theorem integral_betaWeight_mul_norm_profile_sub_le {β r x l : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (F : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁)
    (hx : x ∈ Icc 0 1) (hl : l ∈ Icc 0 (1/4)) :
    (∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v*
      ‖F.1 (clampAngularSegment v)-F.1 (clampAngularSegment (angularBetaArgument x v l))‖) ≤
      ‖F‖*(angularBetaPathCap β r*l) := by
  let μ := volume.restrict (Ioc (0:ℝ) l)
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  let H (tv : ℝ × ℝ) := angularBetaWeight β β tv.2*angularCenterWeight (angularBetaArgument x tv.2 tv.1)^(-r)
  let W := angularBetaWeight β β
  let f (v : ℝ) := W v*‖F.1 (clampAngularSegment v)-F.1 (clampAngularSegment (angularBetaArgument x v l))‖
  let C := angularBetaPathCap β r
  have hC : 0 ≤ C := angularBetaPathCap_nonneg hr₁
  have hHM : Measurable H := by
    have hW : Measurable W := measurable_angularBetaWeight β β
    change Measurable (fun tv : ℝ × ℝ => W tv.2*|2*angularBetaArgument x tv.2 tv.1-1|^(-r))
    unfold angularBetaArgument
    fun_prop
  have hSec : ∀ᵐ t ∂μ, Integrable (fun v => H (t,v)) ν ∧ (∫ v, ‖H (t,v)‖ ∂ν) ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨hI,hL⟩ := integrableOn_betaWeight_mul_path_neg_rpow hβ hβ₁ hr hr₁ hx
      (show t ∈ Icc 0 (1/4) from ⟨ht.1.le,ht.2.trans hl.2⟩)
    refine ⟨hI,?_⟩
    have hN : (∫ v, ‖H (t,v)‖ ∂ν) = ∫ v, H (t,v) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      apply Real.norm_of_nonneg
      exact mul_nonneg (angularBetaWeight_nonneg hv) (Real.rpow_nonneg (abs_nonneg _) _)
    exact hN.trans_le hL
  have hHI : Integrable H (μ.prod ν) := by
    apply (integrable_prod_iff hHM.aestronglyMeasurable).2
    refine ⟨hSec.mono fun _ h => h.1,?_⟩
    refine (integrable_const C).mono' hHM.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hSec] with t ht
    exact (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le ht.2
  have hFS (v : ℝ) : ‖F.1 (clampAngularSegment v)‖ ≤ ‖F‖ :=
    (F.1.norm_coe_le_norm _).trans (le_max_left _ _)
  have hFI : Integrable f ν := by
    have hWM : Measurable W := measurable_angularBetaWeight β β
    have hEval : Continuous (fun v : ℝ => F.1 (clampAngularSegment v)) :=
      F.1.continuous.comp continuous_clampAngularSegment
    have hV : Continuous (fun v : ℝ => angularBetaArgument x v l) := by unfold angularBetaArgument; fun_prop
    have hFM : Measurable f := hWM.mul ((hEval.sub (hEval.comp hV)).norm.measurable)
    refine ((integrableOn_angularBetaWeight hβ hβ).mul_const (2*‖F‖)).mono' hFM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hW₀ : 0 ≤ W v := angularBetaWeight_nonneg hv
    rw [Real.norm_of_nonneg (mul_nonneg hW₀ (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_le_add (hFS _) (hFS _)).trans_eq (by ring))) hW₀
  have hFle : ∀ᵐ v ∂ν, f v ≤ ‖F‖*(∫ t, H (t,v) ∂μ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hW₀ : 0 ≤ W v := angularBetaWeight_nonneg hv
    have h := norm_angularProfileValue_sub_le_betaPath hr₁ F hF hx (Ioo_subset_Icc_self hv)
      (show l ∈ Icc (0:ℝ) 1 from ⟨hl.1,hl.2.trans (by norm_num)⟩)
    change W v*‖F.1 (clampAngularSegment v)-F.1 (clampAngularSegment (angularBetaArgument x v l))‖ ≤ _
    rw [show (∫ t, H (t,v) ∂μ) = W v*(∫ t, angularCenterWeight (angularBetaArgument x v t)^(-r) ∂μ) from
      integral_const_mul (W v) (fun t => angularCenterWeight (angularBetaArgument x v t)^(-r))]
    exact (mul_le_mul_of_nonneg_left h hW₀).trans_eq (by ring)
  have hHC : (∫ tv, H tv ∂μ.prod ν) ≤ C*l := by
    rw [integral_prod H hHI]
    have hI : Integrable (fun _ : ℝ => C) μ := integrable_const _
    have hBound : ∀ᵐ t ∂μ, (∫ v, H (t,v) ∂ν) ≤ C := by
      filter_upwards [hSec] with t ht
      refine (integral_mono ht.1 ht.1.norm (fun v => Real.le_norm_self _)).trans ht.2
    refine (integral_mono_ae hHI.integral_prod_left hI hBound).trans_eq ?_
    simp [μ,Measure.real,Real.volume_Ioc,hl.1,mul_comm]
  calc
    _ ≤ ∫ v, ‖F‖*(∫ t, H (t,v) ∂μ) ∂ν := integral_mono_ae hFI (hHI.integral_prod_right.const_mul _) hFle
    _ = ‖F‖ * (∫ tv, H tv ∂μ.prod ν) := by rw [integral_const_mul,integral_prod_symm H hHI]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHC (norm_nonneg _)

end LevyProbe
