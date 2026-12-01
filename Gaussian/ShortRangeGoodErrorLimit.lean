module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith

/-! Passing pathwise error limits and bounded localizations to probabilities. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace LevyProbe

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- A pathwise vanishing observable on a measurable good event also
vanishes in probability on that event. -/
theorem tendsto_measure_good_abs_gt_of_pathwise_zero
    (good : Set Ω) (hGood : MeasurableSet good) (f : ℕ → Ω → ℝ)
    (hMeas : ∀ m, AEMeasurable (f m) P)
    (hLim : ∀ ω ∈ good, Tendsto (fun m => f m ω) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => P (good ∩ {ω | ε < |f m ω|})) atTop (𝓝 0) := by
  let G (m : ℕ) := good.indicator (f m)
  have hG : ∀ᵐ ω ∂P, Tendsto (fun m => G m ω) atTop (𝓝 ((fun _ : Ω => (0:ℝ)) ω)) := by
    apply ae_of_all
    intro ω
    by_cases h : ω ∈ good
    · simpa only [G,indicator_of_mem h] using hLim ω h
    · simpa only [G,indicator_of_notMem h] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  have hT := tendstoInMeasure_of_tendsto_ae (fun m => ((hMeas m).indicator hGood).aestronglyMeasurable) hG
  have hProb : Tendsto (fun m => P {ω | ε ≤ |G m ω|}) atTop (𝓝 0) := by
    simpa only [sub_zero,Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp hT ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProb (fun _ => bot_le) fun m => ?_
  apply measure_mono
  rintro ω ⟨hω,h⟩
  exact show ε ≤ |G m ω| from by simpa only [G,indicator_of_mem hω] using h.le

/-- Convergence in probability on nested bounded events exhausts their
good union in a finite measure space. -/
theorem tendsto_measure_good_inter_of_exhaustion
    (good : Set Ω) (hGood : MeasurableSet good) (bounded : ℕ → Set Ω)
    (hBounded : ∀ k, MeasurableSet (bounded k)) (hMono : Monotone bounded)
    (hCover : (⋃ k, bounded k) = good) (bad : ℕ → Set Ω)
    (hBound : ∀ k, Tendsto (fun m => P (bounded k ∩ bad m)) atTop (𝓝 0)) :
    Tendsto (fun m => P (good ∩ bad m)) atTop (𝓝 0) := by
  let tail (k : ℕ) := good \ bounded k
  have hTailMono : Antitone tail := fun k l hkl ω hω => ⟨hω.1,fun h => hω.2 (hMono hkl h)⟩
  have hTailEmpty : (⋂ k, tail k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hGoodω : ω ∈ good := (mem_iInter.mp hω 0).1
    rw [← hCover] at hGoodω
    obtain ⟨k,hk⟩ := mem_iUnion.mp hGoodω
    exact (mem_iInter.mp hω k).2 hk
  have hTail : Tendsto (fun k => P (tail k)) atTop (𝓝 0) := by
    change Tendsto (P ∘ tail) atTop (𝓝 0)
    simpa only [hTailEmpty,measure_empty] using
      tendsto_measure_iInter_atTop (μ := P) (s := tail) (fun k => (hGood.diff (hBounded k)).nullMeasurableSet)
        hTailMono ⟨0,measure_ne_top _ _⟩
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  have hδ₂ : 0 < δ/2 := ENNReal.div_pos_iff.mpr ⟨hδ.ne',by norm_num⟩
  obtain ⟨k,hK⟩ := ENNReal.tendsto_atTop_zero.mp hTail (δ/2) hδ₂
  obtain ⟨m₀,hm₀⟩ := ENNReal.tendsto_atTop_zero.mp (hBound k) (δ/2) hδ₂
  refine ⟨m₀,fun m hm => ?_⟩
  have hSplit : good ∩ bad m ⊆ (bounded k ∩ bad m) ∪ tail k := by
    rintro ω ⟨hω,hBad⟩
    by_cases h : ω ∈ bounded k
    · exact Or.inl ⟨h,hBad⟩
    · exact Or.inr ⟨hω,h⟩
  exact ((measure_mono hSplit).trans (measure_union_le _ _)).trans
    ((add_le_add (hm₀ m hm) (hK k le_rfl)).trans_eq (ENNReal.add_halves δ))

end LevyProbe
