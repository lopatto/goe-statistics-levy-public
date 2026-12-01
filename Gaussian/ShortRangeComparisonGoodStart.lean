module

public import Gaussian.ShortRangeAveragedEvent
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-! Choosing a good auxiliary start after averaging its initial energy. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped ENNReal

namespace LevyProbe

/-- If a nonnegative initial error has bounded mean, one can attain
twice that bound outside any bad set of measure below one half. -/
theorem exists_shortRange_goodStart_of_integral_le {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (Q : T → ℝ) (hQ : Integrable Q ν)
    (hNonneg : ∀ t, 0 ≤ Q t) {M : ℝ} (hM : 0 < M) (hMean : (∫ t, Q t ∂ν) ≤ M)
    (bad : Set T) (hBad : ν bad < 2⁻¹) : ∃ t ∉ bad, Q t ≤ 2 * M := by
  let G (t : T) := ENNReal.ofReal (Q t)
  let L := ENNReal.ofReal (2 * M)
  have hLpos : 0 < 2 * M := mul_pos (by norm_num) hM
  have hL : L ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hLpos
  have hG : AEMeasurable G ν := hQ.aemeasurable.ennreal_ofReal
  have hInt : (∫⁻ t, G t ∂ν) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hQ (Eventually.of_forall hNonneg)]
    exact ENNReal.ofReal_le_ofReal hMean
  have hTail := meas_ge_le_lintegral_div hG hL ENNReal.ofReal_ne_top
  have hHalf : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← one_div (2 : ℝ),ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
    norm_num [one_div]
  have hFrac : ENNReal.ofReal M / L = 2⁻¹ := by
    unfold L
    rw [← ENNReal.ofReal_div_of_pos hLpos,show M / (2 * M) = 2⁻¹ by field_simp [hM.ne']]
    exact hHalf
  have hHigh : ν {t | 2 * M < Q t} ≤ 2⁻¹ := by
    refine (measure_mono (show {t | 2 * M < Q t} ⊆ {t | L ≤ G t} from fun t ht =>
      ENNReal.ofReal_le_ofReal ht.le)).trans ((hTail.trans (ENNReal.div_le_div_right hInt L)).trans_eq hFrac)
  by_contra! hNo
  have hCover : (univ : Set T) ⊆ bad ∪ {t | 2 * M < Q t} := by
    intro t _
    by_cases ht : t ∈ bad
    · exact Or.inl ht
    · exact Or.inr (hNo t ht)
  have hOne : (1 : ℝ≥0∞) ≤ ν bad + 2⁻¹ := by
    simpa only [measure_univ] using ((measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hHigh)))
  have hLt : ν bad + 2⁻¹ < (1 : ℝ≥0∞) := by
    calc
      _ < (2 : ℝ≥0∞)⁻¹ + 2⁻¹ := ENNReal.add_lt_add_right (by norm_num) hBad
      _ = _ := by
        rw [← hHalf,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  exact hLt.not_ge hOne

/-- With overwhelming conditional start-time good events, a start with
both a small initial error and a good remainder exists on a common
sample event. No measurable selection is needed for the endpoint bound. -/
theorem measure_no_shortRange_goodStart_le {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (ν : Measure T) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : T × Ω → ℝ) (bad : Set (T × Ω)) (hBad : MeasurableSet bad)
    (good : Set Ω) {ε₀ ε : ℝ≥0∞} (hGood : μ goodᶜ ≤ ε₀)
    {M : ℝ} (hM : 0 < M)
    (hQ : ∀ ω ∈ good, Integrable (fun t => Q (t,ω)) ν)
    (hNonneg : ∀ ω ∈ good, ∀ t, 0 ≤ Q (t,ω))
    (hMean : ∀ ω ∈ good, (∫ t, Q (t,ω) ∂ν) ≤ M)
    (hSection : ∀ t, μ ((fun ω => (t,ω)) ⁻¹' bad) ≤ ε) :
    μ {ω | ¬ ∃ t, (t,ω) ∉ bad ∧ Q (t,ω) ≤ 2 * M} ≤ ε₀ + ε / 2⁻¹ := by
  let Z (ω : Ω) := ∫⁻ t, bad.indicator (1 : T × Ω → ℝ≥0∞) (t,ω) ∂ν
  have hLarge : μ {ω | 2⁻¹ ≤ Z ω} ≤ ε / 2⁻¹ :=
    measure_averaged_bad_event_le ν μ bad hBad (by norm_num) (by norm_num) hSection
  have hFiber (ω : Ω) : Z ω = ν ((fun t => (t,ω)) ⁻¹' bad) := by
    let fiber : Set T := (fun t => (t,ω)) ⁻¹' bad
    have hS : MeasurableSet fiber := (measurable_id.prodMk measurable_const) hBad
    rw [← lintegral_indicator_one (μ := ν) hS]
    apply lintegral_congr
    intro t
    by_cases ht : (t,ω) ∈ bad
    · have hts : t ∈ fiber := ht
      simp [ht,hts]
    · have hts : t ∉ fiber := ht
      simp [ht,hts]
  have hCover : {ω | ¬ ∃ t, (t,ω) ∉ bad ∧ Q (t,ω) ≤ 2 * M} ⊆ goodᶜ ∪ {ω | 2⁻¹ ≤ Z ω} := by
    intro ω hω
    by_cases hg : ω ∈ good
    · apply Set.mem_union_right
      by_contra hz
      have hz' : Z ω < (2 : ℝ≥0∞)⁻¹ := lt_of_not_ge hz
      rw [hFiber] at hz'
      exact hω (exists_shortRange_goodStart_of_integral_le ν (fun t => Q (t,ω)) (hQ ω hg)
        (hNonneg ω hg) hM (hMean ω hg) _ hz')
    · exact Set.mem_union_left _ hg
  exact (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add hGood hLarge))

end LevyProbe
