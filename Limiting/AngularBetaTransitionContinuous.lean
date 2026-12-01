module

public import Limiting.AngularBetaDerivative
import Limiting.AngularBetaPathBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Continuity of the beta averaging of smooth angular derivatives. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

theorem ae_mem_Ioo_betaMeasure (a b : ℝ) : ∀ᵐ t ∂betaMeasure a b, t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change betaMeasure a b ((Ioo (0 : ℝ) 1)ᶜ) = 0
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  apply setLIntegral_eq_zero measurableSet_Ioo.compl
  intro t ht
  by_cases h : t ≤ 0
  · exact betaPDF_eq_zero_of_nonpos h
  · exact betaPDF_eq_zero_of_one_le (le_of_not_gt fun hh => ht ⟨lt_of_not_ge h, hh⟩)

/-- The unweighted beta transition of a continuous input is continuous on the closed segment. -/
theorem continuousOn_angularBetaTransition {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {d : ℝ → ℂ} (hd : Continuous d) : ContinuousOn (angularBetaTransition β d) (Icc 0 1) := by
  let μ := betaMeasure β β
  let ν := betaMeasure (1 - β) (2 * β)
  let I := Icc (0 : ℝ) 1
  let f (x : ℝ) (v l : ℝ) := d (angularBetaArgument x v l)
  let F (x v : ℝ) : ℂ := ∫ l, f x v l ∂ν
  let : IsProbabilityMeasure μ := isProbabilityMeasureBeta hβ hβ
  let : IsProbabilityMeasure ν := isProbabilityMeasureBeta (sub_pos.mpr hβ₁) (by positivity)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  let M := max M₀ 0
  have hM (x : ℝ) (hx : x ∈ I) : ‖d x‖ ≤ M := (hM₀ x hx).trans (le_max_left _ _)
  have hCap (x : ℝ) (hx : x ∈ I) (v : ℝ) (hv : v ∈ Ioo 0 1) :
      ∀ᵐ l ∂ν, ‖f x v l‖ ≤ M := by
    filter_upwards [ae_mem_Ioo_betaMeasure (1 - β) (2 * β)] with l hl
    exact hM _ (angularBetaArgument_mem_unit hx (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hl))
  have hF (v : ℝ) (hv : v ∈ Ioo 0 1) : ContinuousOn (fun x => F x v) I := by
    unfold F
    refine continuousOn_of_dominated (fun x _ => ?_) (fun x hx => hCap x hx v hv)
      (integrable_const M) (Eventually.of_forall fun l => ?_)
    · have hc : Continuous (f x v) := by unfold f angularBetaArgument; fun_prop
      exact hc.stronglyMeasurable.aestronglyMeasurable
    · have hc : Continuous (fun x => f x v l) := by unfold f angularBetaArgument; fun_prop
      exact hc.continuousOn
  change ContinuousOn (fun x => ∫ v, F x v ∂μ) I
  refine continuousOn_of_dominated (fun x _ => ?_) (fun x hx => ?_) (integrable_const M) ?_
  · have hc : Continuous (fun p : ℝ × ℝ => f x p.1 p.2) := by unfold f angularBetaArgument; fun_prop
    exact (hc.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
  · filter_upwards [ae_mem_Ioo_betaMeasure β β] with v hv
    simpa [F] using norm_integral_le_of_norm_le_const (hCap x hx v hv)
  · exact (ae_mem_Ioo_betaMeasure β β).mono fun v hv => hF v hv

private theorem integrable_angularBetaTransition_smooth {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {d : ℝ → ℂ} (hd : Continuous d) {x : ℝ} (hx : x ∈ Icc 0 1) :
    let μ := betaMeasure β β
    let ν := betaMeasure (1 - β) (2 * β)
    (∀ v ∈ Ioo (0 : ℝ) 1, Integrable (fun l => d (angularBetaArgument x v l)) ν) ∧
      Integrable (fun v => ∫ l, d (angularBetaArgument x v l) ∂ν) μ := by
  dsimp only
  let μ := betaMeasure β β
  let ν := betaMeasure (1 - β) (2 * β)
  let f (v l : ℝ) := d (angularBetaArgument x v l)
  let : IsProbabilityMeasure μ := isProbabilityMeasureBeta hβ hβ
  let : IsProbabilityMeasure ν := isProbabilityMeasureBeta (sub_pos.mpr hβ₁) (by positivity)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  let M := max M₀ 0
  have hCap (v : ℝ) (hv : v ∈ Ioo 0 1) : ∀ᵐ l ∂ν, ‖f v l‖ ≤ M := by
    filter_upwards [ae_mem_Ioo_betaMeasure (1 - β) (2 * β)] with l hl
    exact (hM₀ _ (angularBetaArgument_mem_unit hx (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hl))).trans
      (le_max_left _ _)
  constructor
  · intro v hv
    have hC : Continuous (f v) := by unfold f angularBetaArgument; fun_prop
    exact (integrable_const M).mono' hC.stronglyMeasurable.aestronglyMeasurable (hCap v hv)
  · have hC : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by unfold f angularBetaArgument; fun_prop
    refine (integrable_const M).mono' (hC.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable ?_
    filter_upwards [ae_mem_Ioo_betaMeasure β β] with v hv
    simpa using norm_integral_le_of_norm_le_const (hCap v hv)

theorem angularBetaTransition_sub {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) {d e : ℝ → ℂ}
    (hd : Continuous d) (he : Continuous e) {x : ℝ} (hx : x ∈ Icc 0 1) :
    angularBetaTransition β (fun y => d y - e y) x = angularBetaTransition β d x - angularBetaTransition β e x := by
  obtain ⟨hD₁, hD₂⟩ := integrable_angularBetaTransition_smooth hβ hβ₁ hd hx
  obtain ⟨hE₁, hE₂⟩ := integrable_angularBetaTransition_smooth hβ hβ₁ he hx
  unfold angularBetaTransition
  rw [← integral_sub hD₂ hE₂]
  apply integral_congr_ae
  filter_upwards [ae_mem_Ioo_betaMeasure β β] with v hv
  exact integral_sub (hD₁ v hv) (hE₁ v hv)

end LevyProbe
