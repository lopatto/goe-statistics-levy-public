module

public import Limiting.AngularBetaTransitionContinuous

/-! A common measure below every beta transition on the closed segment. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

namespace LevyProbe

/-- The transition law of the reflected pair of independent beta variables. -/
def angularBetaTransitionMeasure (β x : ℝ) : Measure ℝ :=
  ((betaMeasure β β).prod (betaMeasure (1 - β) (2 * β))).map
    (fun p : ℝ × ℝ => angularBetaArgument x p.1 p.2)

theorem isProbabilityMeasure_angularBetaTransitionMeasure {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (x : ℝ) :
    IsProbabilityMeasure (angularBetaTransitionMeasure β x) := by
  let : IsProbabilityMeasure (betaMeasure β β) := isProbabilityMeasureBeta hβ hβ
  let : IsProbabilityMeasure (betaMeasure (1 - β) (2 * β)) :=
    isProbabilityMeasureBeta (sub_pos.mpr hβ₁) (by positivity)
  have hM : Measurable (fun p : ℝ × ℝ => angularBetaArgument x p.1 p.2) := by
    unfold angularBetaArgument
    fun_prop
  unfold angularBetaTransitionMeasure
  exact (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance

private theorem betaMeasure_interval_pos {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) : 0 < betaMeasure a b (Ioo u v) := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo,
    setLIntegral_pos_iff (show Measurable (betaPDF a b) from (measurable_betaPDFReal a b).ennreal_ofReal)]
  have hSub : Ioo u v ⊆ Function.support (betaPDF a b) ∩ Ioo u v := by
    intro t ht
    refine ⟨?_, ht⟩
    exact (ENNReal.ofReal_pos.mpr (betaPDFReal_pos (hu.trans_lt ht.1) (ht.2.trans_le hv) ha hb)).ne'
  exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv) :
    0 < (volume : Measure ℝ) (Ioo u v)).trans_le (measure_mono hSub)

private theorem le_betaMeasure_symmetric {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ENNReal.ofReal ((beta β β)⁻¹) • volume.restrict (Ioo (0 : ℝ) 1) ≤ betaMeasure β β := by
  apply Measure.le_iff.2
  intro s hs
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, betaMeasure, withDensity_apply _ hs]
  have hSub : s ∩ Ioo (0 : ℝ) 1 ⊆ s := inter_subset_left
  have hD (t : ℝ) (ht : t ∈ s ∩ Ioo (0 : ℝ) 1) : ENNReal.ofReal ((beta β β)⁻¹) ≤ betaPDF β β t := by
    rw [betaPDF_of_pos_lt_one ht.2.1 ht.2.2]
    apply ENNReal.ofReal_le_ofReal
    rw [one_div]
    have hA : 1 ≤ t ^ (β - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.2.1 ht.2.2.le (by linarith)
    have hB : 1 ≤ (1 - t) ^ (β - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (sub_pos.mpr ht.2.2) (by linarith [ht.2.1]) (by linarith)
    have hc : 0 ≤ (beta β β)⁻¹ := inv_nonneg.mpr (beta_pos hβ hβ).le
    exact (le_mul_of_one_le_right hc hA).trans
      (le_mul_of_one_le_right (mul_nonneg hc (zero_le_one.trans hA)) hB)
  calc
    _ = ∫⁻ t in s ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal ((beta β β)⁻¹) := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ t in s ∩ Ioo (0 : ℝ) 1, betaPDF β β t :=
      setLIntegral_mono ((measurable_betaPDFReal β β).ennreal_ofReal) hD
    _ ≤ _ := lintegral_mono_set hSub

private theorem map_affine_volume {a b : ℝ} (ha : 0 < a) :
    (volume : Measure ℝ).map (fun t => a * t + b) = ENNReal.ofReal a⁻¹ • volume := by
  have h₁ : Measurable (fun t : ℝ => a * t) := by fun_prop
  have h₂ : Measurable (fun t : ℝ => t + b) := by fun_prop
  rw [show (fun t : ℝ => a * t + b) = (fun t : ℝ => t + b) ∘ (fun t : ℝ => a * t) from rfl,
    ← Measure.map_map h₂ h₁, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
    Measure.map_smul _ h₂.aemeasurable, map_add_right_eq_self]

private theorem affine_beta_minorization {β x l : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hx : x ∈ Icc 0 1)
    (hl : l ∈ Ioo (0 : ℝ) (1 / 4)) {s : Set ℝ} (hs : MeasurableSet s) :
    ENNReal.ofReal ((beta β β)⁻¹) * volume (s ∩ Ioo (1 / 4 : ℝ) (3 / 4)) ≤
      betaMeasure β β ((fun v => angularBetaArgument x v l) ⁻¹' s) := by
  let a := 1 - l
  let b := l * (1 - x)
  let A (v : ℝ) := angularBetaArgument x v l
  let T := s ∩ Ioo (1 / 4 : ℝ) (3 / 4)
  have ha : 0 < a := by unfold a; linarith [hl.2]
  have hB : b ≤ 1 / 4 := by
    have h : b ≤ l := mul_le_of_le_one_right hl.1.le (by linarith [hx.1])
    exact h.trans hl.2.le
  have hb : 0 ≤ b := mul_nonneg hl.1.le (sub_nonneg.mpr hx.2)
  have hM : Measurable A := by unfold A angularBetaArgument; fun_prop
  have hT : MeasurableSet T := hs.inter measurableSet_Ioo
  have hSub : A ⁻¹' T ⊆ Ioo (0 : ℝ) 1 := by
    intro v hv
    have h₁ : (1 / 4 : ℝ) < a * v + b := hv.2.1
    have h₂ : a * v + b < (3 / 4 : ℝ) := hv.2.2
    have h₃ : (3 / 4 : ℝ) ≤ a + b := by unfold a; linarith [hl.2]
    constructor
    · by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
    · by_contra! h
      have h' := le_mul_of_one_le_right ha.le h
      linarith
  have hA : (volume : Measure ℝ) (A ⁻¹' T) = ENNReal.ofReal a⁻¹ * volume T := by
    rw [← Measure.map_apply hM hT, show A = fun v => a * v + b from rfl, map_affine_volume ha,
      smul_apply, smul_eq_mul]
  have h₁ : (1 : ℝ) ≤ a⁻¹ := by
    have h' : a ≤ 1 := by unfold a; linarith [hl.1]
    simpa using (inv_le_inv₀ zero_lt_one ha).mpr h'
  let c := ENNReal.ofReal ((beta β β)⁻¹)
  calc
    _ = c * volume T := rfl
    _ ≤ c * (ENNReal.ofReal a⁻¹ * volume T) := by
      have haI : (1 : ℝ≥0∞) ≤ ENNReal.ofReal a⁻¹ := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h₁
      have hI : volume T ≤ ENNReal.ofReal a⁻¹ * volume T := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right haI (show 0 ≤ volume T from zero_le)
      exact mul_le_mul_of_nonneg_left hI (show 0 ≤ c from zero_le)
    _ = (c • volume.restrict (Ioo (0 : ℝ) 1)) (A ⁻¹' T) := by
      rw [← hA, smul_apply, smul_eq_mul, Measure.restrict_apply (hM hT), inter_eq_left.mpr hSub]
    _ ≤ betaMeasure β β (A ⁻¹' T) := le_betaMeasure_symmetric hβ hβ₁ _
    _ ≤ _ := measure_mono (preimage_mono inter_subset_left)

/-- The beta transition dominates a fixed positive multiple of Lebesgue measure on a central interval. -/
theorem exists_angularBetaTransition_minorization {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ε < 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      ε • volume.restrict (Ioo (1 / 4 : ℝ) (3 / 4)) ≤ angularBetaTransitionMeasure β x := by
  let L := betaMeasure (1 - β) (2 * β)
  let S := Ioo (0 : ℝ) (1 / 4)
  let c := ENNReal.ofReal ((beta β β)⁻¹)
  let ε := min (1 / 2 : ℝ≥0∞) (c * L S)
  have hL : 0 < L S := betaMeasure_interval_pos (sub_pos.mpr hβ₁) (by positivity) le_rfl (by norm_num) (by norm_num)
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (inv_pos.mpr (beta_pos hβ hβ))
  refine ⟨ε, lt_min (by norm_num) (pos_iff_ne_zero.mpr (mul_ne_zero hc.ne' hL.ne')),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro x hx
  apply Measure.le_iff.2
  intro T hT
  let F (p : ℝ × ℝ) := angularBetaArgument x p.1 p.2
  have hF : Measurable F := by unfold F angularBetaArgument; fun_prop
  let : IsProbabilityMeasure L := isProbabilityMeasureBeta (sub_pos.mpr hβ₁) (by positivity)
  let : IsProbabilityMeasure (betaMeasure β β) := isProbabilityMeasureBeta hβ hβ
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hT, angularBetaTransitionMeasure, Measure.map_apply hF hT,
    Measure.prod_apply_symm (hF hT)]
  have hBd (l : ℝ) (hl : l ∈ S) : c * volume (T ∩ Ioo (1 / 4 : ℝ) (3 / 4)) ≤
      betaMeasure β β ((fun v => (v, l)) ⁻¹' (F ⁻¹' T)) := affine_beta_minorization hβ hβ₁ hx hl hT
  calc
    _ ≤ (c * L S) * volume (T ∩ Ioo (1 / 4 : ℝ) (3 / 4)) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le
    _ = ∫⁻ l in S, c * volume (T ∩ Ioo (1 / 4 : ℝ) (3 / 4)) ∂L := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      ring
    _ ≤ ∫⁻ l in S, betaMeasure β β ((fun v => (v, l)) ⁻¹' (F ⁻¹' T)) ∂L :=
      setLIntegral_mono' measurableSet_Ioo hBd
    _ ≤ _ := by simpa using lintegral_mono_set (subset_univ S)

end LevyProbe
