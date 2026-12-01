module

public import Limiting.AngularBetaRadialBounds
public import Limiting.AngularBetaRadialDensity
public import Limiting.PositiveFubiniBound

/-! The small, comparable, and large radius contributions to the beta negative moment. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The joint beta density times the negative power of the signed center. -/
def centeredBetaMomentKernel (β r c : ℝ) (x : ℝ × ℝ) : ℝ :=
  angularBetaWeight (2 * β) (1 - β) x.1 *
    (angularBetaWeight β β x.2 * |centeredBetaArgument c x.1 x.2| ^ (-r))

theorem measurable_centeredBetaMomentKernel (β r c : ℝ) : Measurable (centeredBetaMomentKernel β r c) := by
  have hR : Measurable (angularBetaWeight (2 * β) (1 - β)) := measurable_angularBetaWeight _ _
  have hV : Measurable (angularBetaWeight β β) := measurable_angularBetaWeight _ _
  unfold centeredBetaMomentKernel centeredBetaArgument
  fun_prop

private theorem centeredBetaMomentKernel_nonneg {β r c : ℝ} {x : ℝ × ℝ}
    (hR : x.1 ∈ Ioo 0 1) (hV : x.2 ∈ Ioo 0 1) : 0 ≤ centeredBetaMomentKernel β r c x :=
  mul_nonneg (angularBetaWeight_nonneg hR)
    (mul_nonneg (angularBetaWeight_nonneg hV) (Real.rpow_nonneg (abs_nonneg _) _))

private theorem centeredBetaMomentKernel_ae_nonneg {β r c : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hSub : S ⊆ Ioo (0 : ℝ) 1) : 0 ≤ᵐ[(volume.restrict S).prod (volume.restrict (Ioo 0 1))]
      centeredBetaMomentKernel β r c := by
  have h := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict S)
    (ν := volume.restrict (Ioo (0 : ℝ) 1)) (hS.prod measurableSet_Ioo)).mpr
    ((ae_restrict_mem hS).mono fun R hR =>
      (ae_restrict_mem measurableSet_Ioo).mono fun v hv => (show (R, v) ∈ S ×ˢ Ioo 0 1 from ⟨hR, hv⟩))
  filter_upwards [h] with p hp
  exact centeredBetaMomentKernel_nonneg (hSub hp.1) hp.2

theorem centeredBetaNegativeMoment_small {β r c : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r)
    (hc : 0 < |c|) (hc₁ : |c| ≤ 1) :
    let μ := (volume.restrict (Ioo (0 : ℝ) (|c| / 4))).prod (volume.restrict (Ioo 0 1))
    Integrable (centeredBetaMomentKernel β r c) μ ∧
      (∫ x, centeredBetaMomentKernel β r c x ∂μ) ≤
        ((2 : ℝ) ^ r * (3 / 4 : ℝ) ^ (-β) * (1 / 4 : ℝ) ^ (2 * β) /
          (2 * β) * ∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v) * |c| ^ (2 * β - r) := by
  dsimp only
  let S := Ioo (0 : ℝ) (|c| / 4)
  let μ := volume.restrict S
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let D := angularBetaWeight (2 * β) (1 - β)
  let V := angularBetaWeight β β
  let M := (|c| / 2) ^ (-r)
  let F := centeredBetaMomentKernel β r c
  let B (x : ℝ × ℝ) := M * (D x.1 * V x.2)
  have hS : S ⊆ Ioo (0 : ℝ) 1 := by
    intro R hR
    exact ⟨hR.1, hR.2.trans_le (by linarith)⟩
  have hD : Integrable D μ := (integrableOn_angularBetaWeight (by positivity : 0 < 2 * β) (sub_pos.mpr hβ₁)).mono_set hS
  have hV : Integrable V ν := integrableOn_angularBetaWeight hβ hβ
  have hBI : Integrable B (μ.prod ν) := (hD.mul_prod hV).const_mul _
  have hAE : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, p.1 ∈ S ∧ p.2 ∈ Ioo 0 1 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioo : MeasurableSet S).prod measurableSet_Ioo)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun R hR =>
        (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ⟨hR, hv⟩)
  have hCap : F ≤ᵐ[μ.prod ν] B := by
    filter_upwards [hAE] with p hp
    have hG := centeredBetaArgument_abs_ge_small hc₁ hp.1.1.le hp.1.2.le (Ioo_subset_Icc_self hp.2)
    have hP := Real.rpow_le_rpow_of_nonpos (half_pos hc) hG (neg_nonpos.mpr hr.le)
    have hP' : |centeredBetaArgument c p.1 p.2| ^ (-r) ≤ M := hP
    have hD₀ := angularBetaWeight_nonneg (a := 2 * β) (b := 1 - β) (hS hp.1)
    have hV₀ := angularBetaWeight_nonneg (a := β) (b := β) hp.2
    unfold F centeredBetaMomentKernel B
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP' hV₀) hD₀).trans_eq (by unfold D V; ring)
  have hPos : 0 ≤ᵐ[μ.prod ν] F := centeredBetaMomentKernel_ae_nonneg measurableSet_Ioo hS
  have hI : Integrable F (μ.prod ν) := by
    refine hBI.mono' (measurable_centeredBetaMomentKernel β r c).aestronglyMeasurable ?_
    filter_upwards [hPos, hCap] with p hp hP
    rw [Real.norm_of_nonneg hp]
    exact hP
  refine ⟨hI, (integral_mono_ae hI hBI hCap).trans ?_⟩
  unfold B
  rw [integral_const_mul, integral_prod_mul]
  have hVnonneg : 0 ≤ ∫ v, V v ∂ν := setIntegral_nonneg measurableSet_Ioo fun _ hv => angularBetaWeight_nonneg hv
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hMass := integral_angularBetaWeight_small_le hβ hβ₁ hc hc₁
  have hIne := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMass hVnonneg) hM
  refine hIne.trans_eq ?_
  unfold M
  rw [Real.div_rpow (abs_nonneg _) (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
    div_inv_eq_mul, show |c| / 4 = (1 / 4) * |c| by ring,
    Real.mul_rpow (by norm_num : 0 ≤ (1 / 4 : ℝ)) (abs_nonneg _)]
  rw [show 2 * β - r = -r + 2 * β by ring, Real.rpow_add hc]
  ring

/-- The same beta integral bound when the radial negative power is below the first shape. -/
theorem integrableOn_angularBetaWeight_times_neg_rpow {a b m : ℝ} (ha : 0 < a - m) (hb : 0 < b) :
    IntegrableOn (fun R => angularBetaWeight a b R * R ^ (-m)) (Ioo (0 : ℝ) 1) := by
  refine (integrableOn_angularBetaWeight ha hb).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
  exact (angularBetaWeight_mul_neg_rpow hR.1).symm

private theorem largerRadius_bounds {c R : ℝ} (hc₁ : |c| ≤ 1)
    (hR : R ∈ Ioo (min (4 * |c|) (3 / 4)) 1) :
    (3 / 4 : ℝ) * |c| ≤ R ∧ |(1 - R) * c| ≤ R / 2 := by
  have hR₀ : 0 ≤ R := (le_min (by positivity) (by norm_num)).trans hR.1.le
  have hRc : 0 ≤ 1 - R := sub_nonneg.mpr hR.2.le
  rw [abs_mul, abs_of_nonneg hRc]
  rcases min_choice (4 * |c|) (3 / 4 : ℝ) with hMin | hMin
  · have hR₁ := hR.1
    rw [hMin] at hR₁
    refine ⟨by linarith [abs_nonneg c], ?_⟩
    have h := mul_le_of_le_one_left (abs_nonneg c) (by linarith : 1 - R ≤ 1)
    linarith [abs_nonneg c]
  · have hR₁ := hR.1
    rw [hMin] at hR₁
    refine ⟨by linarith, ?_⟩
    have h := mul_le_of_le_one_right hRc hc₁
    linarith

/-- Normalize only as much of the large-radius singularity as the first beta shape allows. -/
theorem centeredBetaNegativeMoment_large {β r k c : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hk : k ≤ r) (hkβ : k < 2 * β) (hc : 0 < |c|) (hc₁ : |c| ≤ 1) :
    let μ := (volume.restrict (Ioo (min (4 * |c|) (3 / 4)) (1 : ℝ))).prod
      (volume.restrict (Ioo 0 1))
    let V := ((1 / 8 : ℝ) ^ (β - 1)) ^ 2 * (2 / (1 - r)) +
      (1 / 8 : ℝ) ^ (-r) * ∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v
    Integrable (centeredBetaMomentKernel β r c) μ ∧
      (∫ x, centeredBetaMomentKernel β r c x ∂μ) ≤
        ((2 : ℝ) ^ (-r) * (3 / 4 : ℝ) ^ (-(r - k)) * V *
          (∫ R in Ioo (0 : ℝ) 1, angularBetaWeight (2 * β - k) (1 - β) R)) * |c| ^ (-(r - k)) := by
  dsimp only
  let S := Ioo (min (4 * |c|) (3 / 4)) (1 : ℝ)
  let μ := volume.restrict S
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let V := ((1 / 8 : ℝ) ^ (β - 1)) ^ 2 * (2 / (1 - r)) +
    (1 / 8 : ℝ) ^ (-r) * ∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v
  let α := |c| ^ (-(r - k))
  let C := (2 : ℝ) ^ (-r) * (3 / 4 : ℝ) ^ (-(r - k)) * V
  let D := angularBetaWeight (2 * β - k) (1 - β)
  let B (R : ℝ) := (C * α) * D R
  let F := centeredBetaMomentKernel β r c
  have hS : S ⊆ Ioo (0 : ℝ) 1 := by
    intro R hR
    exact ⟨(le_min (by positivity) (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_lt hR.1, hR.2⟩
  have hVint : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v :=
    setIntegral_nonneg measurableSet_Ioo fun _ hv => angularBetaWeight_nonneg hv
  have hV : 0 ≤ V := by unfold V; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hα : 0 ≤ α := Real.rpow_nonneg (abs_nonneg _) _
  have hDt : IntegrableOn D (Ioo (0 : ℝ) 1) := integrableOn_angularBetaWeight (sub_pos.mpr hkβ) (sub_pos.mpr hβ₁)
  have hBI : Integrable B μ := (hDt.mono_set hS).const_mul _
  have hSec (R : ℝ) (hR : R ∈ S) := integrableOn_betaWeight_mul_centeredBetaArgument
    hβ hβ₁ hr hr₁ (hS hR).1 (largerRadius_bounds hc₁ hR).2
  have hSections : ∀ᵐ R ∂μ, Integrable (fun v => F (R, v)) ν := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet S)] with R hR
    exact (hSec R hR).1.const_mul (angularBetaWeight (2 * β) (1 - β) R)
  have hCap : ∀ᵐ R ∂μ, (∫ v, F (R, v) ∂ν) ≤ B R := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet S)] with R hR
    have hRpos : 0 < R := (hS hR).1
    have hd := angularBetaWeight_nonneg (a := 2 * β) (b := 1 - β) (hS hR)
    have hQ := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hc)
      (largerRadius_bounds hc₁ hR).1 (neg_nonpos.mpr (sub_nonneg.mpr hk))
    have hQ' : R ^ (-r) ≤ ((3 / 4 : ℝ) ^ (-(r - k)) * α) * R ^ (-k) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) (abs_nonneg _)] at hQ
      have hE : R ^ (-r) = R ^ (-(r - k)) * R ^ (-k) := by
        rw [← Real.rpow_add hRpos, show -(r - k) + -k = -r by ring]
      rw [hE]
      exact mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hRpos.le _)
    dsimp only [F, centeredBetaMomentKernel]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hSec R hR).2 hd).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hRpos.le]
    have hBound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ'
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-r))) hV) hd
    refine hBound.trans_eq ?_
    unfold B C D
    rw [← angularBetaWeight_mul_neg_rpow hRpos]
    ring
  have h := integrable_prod_and_integral_le_of_sections (measurable_centeredBetaMomentKernel β r c)
    (centeredBetaMomentKernel_ae_nonneg (measurableSet_Ioo : MeasurableSet S) hS)
    hSections hBI hCap
  refine ⟨h.1, h.2.trans ?_⟩
  unfold B
  rw [integral_const_mul]
  have hSub := setIntegral_mono_set hDt (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hR =>
    angularBetaWeight_nonneg hR) (Filter.Eventually.of_forall hS)
  exact (mul_le_mul_of_nonneg_left hSub (mul_nonneg hC hα)).trans_eq (by unfold α C; ring)

/-- Comparable radii are integrable by applying the affine singularity estimate before
integrating the symmetric beta variable. -/
theorem centeredBetaNegativeMoment_comparable {β r c : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) (hc : 0 < |c|) (hc₁ : |c| ≤ 1) :
    let μ := (volume.restrict (Ioo (|c| / 4) (min (4 * |c|) (3 / 4)))).prod
      (volume.restrict (Ioo (0 : ℝ) 1))
    let C := 4 * (2 : ℝ) ^ r + (1 / 8 : ℝ) ^ (-r) * (2 * (4 : ℝ) ^ (1 - r) / (1 - r))
    Integrable (centeredBetaMomentKernel β r c) μ ∧
      (∫ x, centeredBetaMomentKernel β r c x ∂μ) ≤
        (((1 / 4 : ℝ) ^ (-β) * (4 : ℝ) ^ |2 * β - 1|) * C *
          (∫ v in Ioo (0 : ℝ) 1, angularBetaWeight β β v)) * |c| ^ (2 * β - r) := by
  dsimp only
  let a := |c| / 4
  let b := min (4 * |c|) (3 / 4)
  let S := Ioo a b
  let μ := volume.restrict S
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let D := angularBetaWeight (2 * β) (1 - β)
  let V := angularBetaWeight β β
  let C := 4 * (2 : ℝ) ^ r + (1 / 8 : ℝ) ^ (-r) * (2 * (4 : ℝ) ^ (1 - r) / (1 - r))
  let A := (1 / 4 : ℝ) ^ (-β) * (4 : ℝ) ^ |2 * β - 1|
  let K := A * |c| ^ (2 * β - 1)
  let E := C * |c| ^ (1 - r)
  let F := centeredBetaMomentKernel β r c
  let B (v : ℝ) := (K * E) * V v
  have hab : a ≤ b := le_min (by unfold a; linarith) (by unfold a; linarith)
  have hS : S ⊆ Ioo (0 : ℝ) 1 := by
    intro R hR
    exact ⟨(by positivity : 0 ≤ a).trans_lt hR.1,
      hR.2.trans_le ((min_le_right (4 * |c|) (3 / 4)).trans (by norm_num))⟩
  have hK : 0 ≤ K := by unfold K A; positivity
  have hE : 0 ≤ E := by unfold E C; positivity
  have hV : Integrable V ν := integrableOn_angularBetaWeight hβ hβ
  have hBI : Integrable B ν := hV.const_mul _
  have hSec (v : ℝ) : IntegrableOn (fun R => |centeredBetaArgument c R v| ^ (-r)) S ∧
      (∫ R in S, |centeredBetaArgument c R v| ^ (-r)) ≤ E := by
    obtain ⟨hI, hCap⟩ := integral_centeredBetaArgument_comparable_le (v := v) hr hr₁ hc hc₁
    change IntervalIntegrable _ volume a b at hI
    refine ⟨hI.1.mono_set Ioo_subset_Ioc_self, ?_⟩
    rwa [show S = Ioo a b from rfl, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hDW (v : ℝ) : IntegrableOn (fun R => D R * |centeredBetaArgument c R v| ^ (-r)) S ∧
      (∫ R in S, D R * |centeredBetaArgument c R v| ^ (-r)) ≤ K * E := by
    let P (R : ℝ) := |centeredBetaArgument c R v| ^ (-r)
    have hP : Measurable P := by unfold P centeredBetaArgument; fun_prop
    have hMeas : Measurable (fun R => D R * P R) := (measurable_angularBetaWeight _ _).mul hP
    have hCap (R : ℝ) (hR : R ∈ S) : D R * P R ≤ K * P R := by
      exact mul_le_mul_of_nonneg_right (angularBetaWeight_le_comparable hβ hc hR.1.le hR.2.le)
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hInt : IntegrableOn (fun R => D R * P R) S := by
      refine ((hSec v).1.const_mul K).mono' hMeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet S)] with R hR
      have hD : 0 ≤ D R := angularBetaWeight_nonneg (hS hR)
      rw [Real.norm_of_nonneg (mul_nonneg hD (Real.rpow_nonneg (abs_nonneg _) _))]
      exact hCap R hR
    refine ⟨hInt, (setIntegral_mono_on hInt ((hSec v).1.const_mul K) measurableSet_Ioo hCap).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hSec v).2 hK
  have hEq (v R : ℝ) : F (R, v) = V v * (D R * |centeredBetaArgument c R v| ^ (-r)) := by
    unfold F centeredBetaMomentKernel V D
    ring
  have hSections : ∀ᵐ v ∂ν, Integrable (fun R => F (R, v)) μ := by
    apply ae_of_all
    intro v
    simp_rw [hEq]
    exact (hDW v).1.const_mul _
  have hCap : ∀ᵐ v ∂ν, (∫ R, F (R, v) ∂μ) ≤ B v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    simp_rw [hEq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hDW v).2 (angularBetaWeight_nonneg hv : 0 ≤ V v)).trans_eq (mul_comm _ _)
  have hNonneg : 0 ≤ᵐ[μ.prod ν] F := centeredBetaMomentKernel_ae_nonneg measurableSet_Ioo hS
  have hNonneg' : 0 ≤ᵐ[ν.prod μ] (fun p : ℝ × ℝ => F p.swap) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hNonneg
  have h := integrable_prod_and_integral_le_of_sections
    ((measurable_centeredBetaMomentKernel β r c).comp measurable_swap) hNonneg' hSections hBI hCap
  have hInt : Integrable F (μ.prod ν) := h.1.swap
  refine ⟨hInt, ?_⟩
  rw [← integral_prod_swap]
  refine h.2.trans_eq ?_
  unfold B K E
  rw [integral_const_mul, show 2 * β - r = (2 * β - 1) + (1 - r) by ring, Real.rpow_add hc]
  ring

end LevyProbe
