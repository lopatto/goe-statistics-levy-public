module

public import Gaussian.ShiftFourierFactorial
public import Gaussian.ShiftFourierPhysicalTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! First-coordinate cutoffs with a uniform integrable envelope for the
relative GOE comparison tests. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- First-and-relative coordinates have Euclidean volume Jacobian one. -/
theorem measurePreserving_factorialRelativeCoordinates (k : ℕ) :
    MeasurePreserving (factorialRelativeCoordinates k) volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have he : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  let T (a : ℝ × (Fin k → ℝ)) := (a.1, a.2 + fun _ : Fin k => -a.1)
  let μ := (volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))
  have hM : Measurable T := by
    refine measurable_fst.prodMk (measurable_snd.add ?_)
    exact Measurable.of_eval fun _ => measurable_fst.neg
  have hT : MeasurePreserving T μ μ := by
    refine ⟨hM, ?_⟩
    ext S hS
    change (μ.map T) S = μ S
    rw [Measure.map_apply hM hS]
    dsimp [μ]
    rw [Measure.prod_apply (hM hS), Measure.prod_apply hS]
    apply lintegral_congr
    intro a
    exact (measurePreserving_add_right (volume : Measure (Fin k → ℝ)) (fun _ : Fin k => -a)).measure_preimage
      (measurable_prodMk_left hS).nullMeasurableSet
  have hEq : (factorialRelativeCoordinates k : (Fin (k + 1) → ℝ) → ℝ × (Fin k → ℝ)) = T ∘ e := by
    funext x
    apply Prod.ext rfl
    funext i
    change x i.succ - x 0 = x ((0 : Fin (k + 1)).succAbove i) + -x 0
    rw [Fin.succAbove_zero, sub_eq_add_neg]
  rw [hEq]
  exact hT.comp he

/-- The continuous spatial cutoff is one in `[-R,R]` and zero outside `[-2R,2R]`. -/
def goePhysicalAxisCutoff (R a : ℝ) : ℝ := max 0 (min 1 (2 - |a| / R))

theorem continuous_goePhysicalAxisCutoff (R : ℝ) : Continuous (goePhysicalAxisCutoff R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_abs.div_const R)))

theorem goePhysicalAxisCutoff_nonneg (R a : ℝ) : 0 ≤ goePhysicalAxisCutoff R a := le_max_left _ _

theorem goePhysicalAxisCutoff_le_one (R a : ℝ) : goePhysicalAxisCutoff R a ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem goePhysicalAxisCutoff_eq_one {R a : ℝ} (hR : 0 < R) (ha : |a| ≤ R) :
    goePhysicalAxisCutoff R a = 1 := by
  have h : |a| / R ≤ 1 := (div_le_one hR).mpr ha
  unfold goePhysicalAxisCutoff
  rw [min_eq_left (by linarith only [h]), max_eq_right (by norm_num)]

theorem goePhysicalAxisCutoff_eq_zero {R a : ℝ} (hR : 0 < R) (ha : 2 * R ≤ |a|) :
    goePhysicalAxisCutoff R a = 0 := by
  have h : 2 ≤ |a| / R := (le_div_iff₀ hR).mpr ha
  exact max_eq_left ((min_le_right _ _).trans (by linarith only [h]))

/-- The cutoff applies to the first spatial coordinate only. -/
def goeRelativePhysicalCutoff {k : ℕ} (R : ℝ) (F : ℝ × (Fin k → ℝ) → ℂ)
    (v : Fin (k + 1) → ℝ) : ℂ :=
  goePhysicalAxisCutoff R (v 0) • F (factorialRelativeCoordinates k v)

theorem continuous_goeRelativePhysicalCutoff {k : ℕ} (R : ℝ) {F : ℝ × (Fin k → ℝ) → ℂ}
    (hF : Continuous F) : Continuous (goeRelativePhysicalCutoff R F) :=
  ((continuous_goePhysicalAxisCutoff R).comp (continuous_apply 0)).smul
    (hF.comp (factorialRelativeCoordinates k).continuous)

/-- A compact relative support and a spatial cutoff give compact support in every coordinate. -/
theorem hasCompactSupport_goeRelativePhysicalCutoff {k : ℕ} {R : ℝ} (hR : 0 < R)
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) {F : ℝ × (Fin k → ℝ) → ℂ}
    (hZero : ∀ a w, w ∉ K → F (a, w) = 0) : HasCompactSupport (goeRelativePhysicalCutoff R F) := by
  let e := factorialRelativeCoordinates k
  have hRect : IsCompact (e.symm '' (Icc (-(2 * R)) (2 * R) ×ˢ K)) :=
    (isCompact_Icc.prod hK).image e.symm.continuous
  apply hRect.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hRect.isClosed
  intro v hv
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  have hAbs : |v 0| ≤ 2 * R := by
    by_contra! h
    exact hv (show goeRelativePhysicalCutoff R F v = 0 by
      simp [goeRelativePhysicalCutoff, goePhysicalAxisCutoff_eq_zero hR h.le])
  have hw : (e v).2 ∈ K := by
    by_contra hn
    exact hv (show goeRelativePhysicalCutoff R F v = 0 by
      change goePhysicalAxisCutoff R (v 0) • F (e v) = 0
      rw [show e v = ((e v).1, (e v).2) from rfl, hZero _ _ hn, smul_zero])
  exact ⟨abs_le.mp hAbs, hw⟩

/-- The order-two spatial envelope on compact relative support is integrable
in the full unfolded tuple, before applying the spatial cutoff. -/
theorem integrable_comp_factorialRelativeCoordinates_of_decay {k : ℕ}
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) {F : ℝ × (Fin k → ℝ) → ℂ} (hF : Continuous F)
    (hZero : ∀ a w, w ∉ K → F (a, w) = 0) {C : ℝ}
    (hDecay : ∀ a w, (1 + |a| ^ 2) * ‖F (a, w)‖ ≤ C) :
    Integrable (fun v => F (factorialRelativeCoordinates k v)) := by
  let e := factorialRelativeCoordinates k
  let g := K.indicator (fun _ : Fin k → ℝ => (1 : ℝ))
  let f (a : ℝ) := C * (1 + a ^ 2)⁻¹
  have hC : 0 ≤ C := (by positivity : 0 ≤ (1 + |(0 : ℝ)| ^ 2) * ‖F (0, 0)‖).trans (hDecay 0 0)
  have hKmeas := hK.isClosed.measurableSet
  have hg : Integrable g := by
    unfold g
    rw [integrable_indicator_iff hKmeas]
    exact integrableOn_const hK.measure_lt_top.ne
  have hf : Integrable f := integrable_inv_one_add_sq.const_mul C
  have hInt : Integrable F ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) := by
    refine (hf.mul_prod hg).mono' hF.measurable.aestronglyMeasurable (ae_of_all _ ?_)
    rintro ⟨a, w⟩
    by_cases hw : w ∈ K
    · change ‖F (a, w)‖ ≤ (C * (1 + a ^ 2)⁻¹) * K.indicator (fun _ => (1 : ℝ)) w
      rw [indicator_of_mem hw, mul_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simpa only [sq_abs, mul_comm ‖F (a, w)‖] using hDecay a w
    · simp [g, hw, hZero a w hw]
  exact ((measurePreserving_factorialRelativeCoordinates k).integrable_comp_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hInt

/-- Uniform absolute bound on the spatial cutoff error at order `m`. -/
theorem norm_comp_factorialRelativeCoordinates_sub_physicalCutoff_le {k : ℕ} {R : ℝ} (hR : 0 < R)
    (F : ℝ × (Fin k → ℝ) → ℂ) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hDecay : ∀ a w, (1 + |a| ^ m) * ‖F (a, w)‖ ≤ C) (v : Fin (k + 1) → ℝ) :
    ‖F (factorialRelativeCoordinates k v) - goeRelativePhysicalCutoff R F v‖ ≤ C / (1 + R ^ m) := by
  let z := factorialRelativeCoordinates k v
  by_cases hSmall : |v 0| ≤ R
  · simp only [goeRelativePhysicalCutoff, goePhysicalAxisCutoff_eq_one hR hSmall, one_smul,
      sub_self, norm_zero]
    positivity
  · have hCoeff : ‖(1 - goePhysicalAxisCutoff R (v 0) : ℝ)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (goePhysicalAxisCutoff_le_one _ _))]
      linarith only [goePhysicalAxisCutoff_nonneg R (v 0)]
    change ‖F z - goePhysicalAxisCutoff R (v 0) • F z‖ ≤ _
    rw [show F z - goePhysicalAxisCutoff R (v 0) • F z =
      (1 - goePhysicalAxisCutoff R (v 0)) • F z by rw [sub_smul, one_smul], norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hCoeff).trans ?_
    have hDen : 1 + R ^ m ≤ 1 + |v 0| ^ m :=
      add_le_add le_rfl (pow_le_pow_left₀ hR.le (le_of_not_ge hSmall) m)
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left hDen (norm_nonneg _)).trans ?_
    rw [mul_comm]
    change (1 + |z.1| ^ m) * ‖F (z.1, z.2)‖ ≤ C
    exact hDecay z.1 z.2

end LevyProbe
