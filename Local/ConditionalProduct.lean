module

public import Mathlib.MeasureTheory.Measure.Prod

/-! Conditional probability bounds for finite product models. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- Average a uniform conditional row bound over a good measurable minor set. -/
theorem measureReal_prod_le_of_good_sections {Ω M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] (P : Measure Ω) (Q : Measure M) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {S : Set (Ω × M)} (hS : MeasurableSet S) {G : Set M}
    (hG : MeasurableSet G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m ∈ G, P.real ((fun x => (x,m)) ⁻¹' S) ≤ c) :
    (P.prod Q).real S ≤ c+Q.real Gᶜ := by
  let bad := Gᶜ.indicator (fun _ : M => (1 : ℝ≥0∞))
  have hq : (P.prod Q) S ≤ ENNReal.ofReal c+Q Gᶜ := by
    rw [Measure.prod_apply_symm hS]
    calc
      _ ≤ ∫⁻ m : M, ENNReal.ofReal c+bad m ∂Q := by
        apply lintegral_mono
        intro m
        change P ((fun x => (x,m)) ⁻¹' S) ≤ ENNReal.ofReal c+bad m
        by_cases hm : m ∈ G
        · rw [show bad m = 0 from indicator_of_notMem (not_not_intro hm) _, add_zero,
            ← ENNReal.ofReal_toReal (measure_ne_top P ((fun x => (x,m)) ⁻¹' S))]
          exact ENNReal.ofReal_le_ofReal (h m hm)
        · rw [show bad m = 1 from indicator_of_mem hm _]
          exact (prob_le_one (μ := P)).trans (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal c from bot_le))
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator hG.compl, lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hFin : ENNReal.ofReal c+Q Gᶜ ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,measure_ne_top _ _⟩
  exact (ENNReal.toReal_mono hFin hq).trans_eq
    (by rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.toReal_ofReal hc]; rfl)

end LevyProbe
