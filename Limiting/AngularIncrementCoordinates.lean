module

public import Limiting.FirstQuadrantPolar
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! Polar coordinates for the two Gamma variables, with the increment scaled by the radius. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- Lebesgue measure on the positive half-line. -/
def positiveRadialMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- Lebesgue measure on the interior first-quadrant arc, parametrized by the angle. -/
def firstQuadrantAngleMeasure : Measure ℝ := volume.restrict (Ioo 0 (π / 2))

instance : SigmaFinite positiveRadialMeasure := by
  unfold positiveRadialMeasure
  infer_instance

instance : SigmaFinite firstQuadrantAngleMeasure := by
  unfold firstQuadrantAngleMeasure
  infer_instance

local notation "ν" => positiveRadialMeasure
local notation "ξ" => firstQuadrantAngleMeasure

private def polarWithIncrement (F : (ℝ × ℝ) × ℝ → ℂ) (v : (ℝ × ℝ) × ℝ) : ℂ :=
  v.1.1 • F ((v.1.1 * Real.cos v.1.2, v.1.1 * Real.sin v.1.2), v.2)

private theorem integrable_polarWithIncrement {F : (ℝ × ℝ) × ℝ → ℂ} (hF : Measurable F)
    (hI : Integrable F (((ν).prod ν).prod ν)) :
    Integrable (polarWithIncrement F) (((ν).prod ξ).prod ν) := by
  have hM : Measurable (polarWithIncrement F) := by unfold polarWithIncrement; fun_prop
  refine (integrable_prod_iff' hM.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hI.prod_left_ae] with t ht
    have h := integrableOn_firstQuadrant_iff_polar (fun v => F (v, t))
    unfold IntegrableOn at h
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict] at h
    exact h.mp ht
  · have h := hI.swap.integral_norm_prod_left
    refine h.congr (ae_of_all _ fun t => ?_)
    change (∫ v, ‖F (v, t)‖ ∂(ν).prod ν) = ∫ v, ‖polarWithIncrement F (v, t)‖ ∂(ν).prod ξ
    have h := integral_firstQuadrant_eq_polar (fun v => ‖F (v, t)‖)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict] at h
    unfold positiveRadialMeasure firstQuadrantAngleMeasure
    rw [h]
    apply integral_congr_ae
    have hPos : ∀ᵐ v : ℝ × ℝ ∂(ν).prod ξ, 0 < v.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
        ((ae_restrict_mem measurableSet_Ioi).mono fun _r hr => ae_of_all _ fun _ => hr)
    filter_upwards [hPos] with v hv
    simp [polarWithIncrement, abs_of_pos hv]

private theorem integral_polarWithIncrement {F : (ℝ × ℝ) × ℝ → ℂ} (hF : Measurable F)
    (hI : Integrable F (((ν).prod ν).prod ν)) :
    (∫ v, F v ∂((ν).prod ν).prod ν) = ∫ v, polarWithIncrement F v ∂((ν).prod ξ).prod ν := by
  rw [integral_prod_symm F hI, integral_prod_symm _ (integrable_polarWithIncrement hF hI)]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  have h := integral_firstQuadrant_eq_polar (fun v => F (v, t))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict] at h
  exact h

/-- The two Jacobian factors are the polar radius and the increment scaling by that radius. -/
def polarScaleIncrement (F : (ℝ × ℝ) × ℝ → ℂ) (v : (ℝ × ℝ) × ℝ) : ℂ :=
  v.1.1 ^ 2 • F ((v.1.1 * Real.cos v.1.2, v.1.1 * Real.sin v.1.2), v.1.1 * v.2)

private theorem polarScaleIncrement_eq (F : (ℝ × ℝ) × ℝ → ℂ) (v : (ℝ × ℝ) × ℝ) :
    polarScaleIncrement F v = v.1.1 • polarWithIncrement F (v.1, v.1.1 * v.2) := by
  simp [polarScaleIncrement, polarWithIncrement, pow_two, mul_smul]

private theorem ae_pos_polarRadius : ∀ᵐ v : ℝ × ℝ ∂(ν).prod ξ, 0 < v.1 :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _r hr => ae_of_all _ fun _ => hr)

/-- Joint integrability is preserved by the polar and increment substitutions. -/
theorem integrable_polarScaleIncrement {F : (ℝ × ℝ) × ℝ → ℂ} (hF : Measurable F)
    (hI : Integrable F (((ν).prod ν).prod ν)) :
    Integrable (polarScaleIncrement F) (((ν).prod ξ).prod ν) := by
  have hM : Measurable (polarScaleIncrement F) := by unfold polarScaleIncrement; fun_prop
  have h := integrable_polarWithIncrement hF hI
  refine (integrable_prod_iff hM.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [h.prod_right_ae, ae_pos_polarRadius] with v hv hv₀
    have hSub := (integrableOn_Ioi_comp_mul_left_iff (fun t => polarWithIncrement F (v, t)) 0 hv₀).2
      (by simpa only [mul_zero, positiveRadialMeasure, IntegrableOn] using hv)
    simp only [polarScaleIncrement_eq, positiveRadialMeasure]
    exact hSub.smul v.1
  · refine h.integral_norm_prod_left.congr ?_
    filter_upwards [ae_pos_polarRadius] with v hv₀
    simp only [polarScaleIncrement_eq, norm_smul, Real.norm_of_nonneg hv₀.le]
    have hn := integral_comp_mul_left_Ioi' (fun t => ‖polarWithIncrement F (v, t)‖) 0 hv₀
    simpa only [mul_zero, positiveRadialMeasure, smul_eq_mul, ← integral_const_mul] using hn.symm

/-- Change variables `x = r cos θ`, `y = r sin θ`, `v = rt` in one absolutely integrable integral. -/
theorem integral_polarScaleIncrement {F : (ℝ × ℝ) × ℝ → ℂ} (hF : Measurable F)
    (hI : Integrable F (((ν).prod ν).prod ν)) :
    (∫ v, F v ∂((ν).prod ν).prod ν) = ∫ v, polarScaleIncrement F v ∂((ν).prod ξ).prod ν := by
  rw [integral_polarWithIncrement hF hI, integral_prod _ (integrable_polarWithIncrement hF hI),
    integral_prod _ (integrable_polarScaleIncrement hF hI)]
  apply integral_congr_ae
  filter_upwards [ae_pos_polarRadius] with v hv
  simp only [polarScaleIncrement_eq, integral_smul]
  simpa only [mul_zero, positiveRadialMeasure] using (integral_comp_mul_left_Ioi' (fun t => polarWithIncrement F (v, t)) 0 hv).symm

/-- The post-substitution integral in the angle, increment, radius order of the angular transform. -/
theorem integral_polarIncrement_in_angle_order {F : (ℝ × ℝ) × ℝ → ℂ}
    (hF : Integrable F (((ν).prod ξ).prod ν)) :
    (∫ v, F v ∂((ν).prod ξ).prod ν) = ∫ θ, ∫ t, ∫ r, F ((r, θ), t) ∂ν ∂ν ∂ξ := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc
  let G (v : ℝ × ℝ × ℝ) : ℂ := F ((v.1, v.2.1), v.2.2)
  have hPres : MeasurePreserving e (((ν).prod ξ).prod ν) ((ν).prod ((ξ).prod ν)) :=
    measurePreserving_prodAssoc ν ξ ν
  have hG : Integrable G ((ν).prod ((ξ).prod ν)) :=
    (hPres.integrable_comp_emb e.measurableEmbedding).mp (show Integrable (G ∘ e) _ from hF)
  calc
    _ = ∫ v, G v ∂(ν).prod ((ξ).prod ν) := hPres.integral_comp e.measurableEmbedding G
    _ = ∫ v, ∫ r, G (r, v) ∂ν ∂(ξ).prod ν := integral_prod_symm G hG
    _ = _ := integral_prod _ hG.integral_prod_right

end LevyProbe
