module

public import Gaussian.ShortRangeStoppedCrossing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-! A stopped energy detects a crossing that occurs before any safety breach. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- If a strict crossing occurs while the preceding path is safe, the energy
at the infimum of crossing or unsafe times is at least the threshold. -/
theorem le_shortRange_energy_at_prefix_crossing {F : ℝ → ℝ} (G : Set ℝ)
    {a b q : ℝ} (hF : ContinuousOn F (Icc a b))
    (h : ∃ u ∈ Icc a b, q < F u ∧ Icc a u ⊆ G) :
    q ≤ F (sInf ((Icc a b ∩ {s | s ∉ G ∨ q < F s}) ∪ {b})) := by
  obtain ⟨u,hu,hCross,hSafe⟩ := h
  let A := (Icc a b ∩ {s | s ∉ G ∨ q < F s}) ∪ ({b}:Set ℝ)
  let B := (Icc a u ∩ {s | q < F s}) ∪ ({u}:Set ℝ)
  have hbA : b ∈ A := Or.inr rfl
  have huB : u ∈ B := Or.inr rfl
  have huA : u ∈ A := Or.inl ⟨hu,Or.inr hCross⟩
  have hAB : B ⊆ A := by
    intro s hs
    rcases hs with hs | hs
    · exact Or.inl ⟨⟨hs.1.1,hs.1.2.trans hu.2⟩,Or.inr hs.2⟩
    · exact (mem_singleton_iff.mp hs).symm ▸ huA
  have hBa : BddBelow A := ⟨a,fun s hs => by
    rcases hs with hs | hs
    · exact hs.1.1
    · exact (mem_singleton_iff.mp hs).symm ▸ hu.1.trans hu.2⟩
  have hBb : BddBelow B := hBa.mono hAB
  have hInf : sInf A = sInf B := by
    refine le_antisymm (le_csInf ⟨u,huB⟩ fun s hs => csInf_le hBa (hAB hs)) ?_
    apply le_csInf ⟨b,hbA⟩
    intro s hs
    by_cases hsu : s ≤ u
    · rcases hs with hs | hs
      · have hsu' : s ∈ Icc a u := ⟨hs.1.1,hsu⟩
        have hF := hs.2.resolve_left (not_not_intro (hSafe hsu'))
        exact csInf_le hBb (Or.inl ⟨hsu',hF⟩)
      · exact (csInf_le hBb huB).trans ((mem_singleton_iff.mp hs).symm ▸ hu.2)
    · exact (csInf_le hBb huB).trans (le_of_not_ge hsu)
  change q ≤ F (sInf A)
  rw [hInf]
  exact le_shortRange_energy_firstCrossing (hF.mono (Icc_subset_Icc_right hu.2))
    ⟨u,⟨hu.1,le_rfl⟩,hCross⟩

/-- A stopped expectation controls crossings before the first unsafe time. -/
theorem measure_shortRange_prefixEnergy_crossing_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : ℝ → Set Ω) (F : ℝ → Ω → ℝ) {a b q C : ℝ}
    (hq : 0 < q) (hF₀ : ∀ s w, 0 ≤ F s w)
    (hCont : ∀ᵐ w ∂P, ContinuousOn (fun s => F s w) (Icc a b)) :
    let τ (w : Ω) := sInf ((Icc a b ∩ {s | w ∉ G s ∨ q < F s w}) ∪ {b})
    Integrable (fun w => F (τ w) w) P →
    (∫ w, F (τ w) w ∂P) ≤ C →
    P {w | ∃ u ∈ Icc a b, q < F u w ∧ ∀ s ∈ Icc a u, w ∈ G s} ≤
      ENNReal.ofReal (C/q) := by
  intro τ hInt hE
  let Y (w : Ω) := F (τ w) w
  let A := {w | ∃ u ∈ Icc a b, q < F u w ∧ ∀ s ∈ Icc a u, w ∈ G s}
  have hCover : ∀ᵐ w ∂P, w ∈ A → w ∈ {w | 1 ≤ q⁻¹*Y w} := by
    filter_upwards [hCont] with w hc hw
    have hLevel : q ≤ Y w :=
      le_shortRange_energy_at_prefix_crossing {s | w ∈ G s} hc hw
    change 1 ≤ q⁻¹*Y w
    simpa only [inv_mul_cancel₀ hq.ne'] using
      mul_le_mul_of_nonneg_left hLevel (inv_nonneg.mpr hq.le)
  calc
    P A ≤ P {w | 1 ≤ q⁻¹*Y w} := measure_mono_ae hCover
    _ ≤ ENNReal.ofReal (∫ w, q⁻¹*Y w ∂P) :=
      (hInt.const_mul q⁻¹).measure_le_integral
        (ae_of_all _ fun w => mul_nonneg (inv_nonneg.mpr hq.le) (hF₀ _ _)) (fun _ hw => hw)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hq.le)

end LevyProbe
