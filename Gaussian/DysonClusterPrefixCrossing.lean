module

public import Gaussian.DysonClusterLowerCrossing
public import Gaussian.ShortRangePrefixCrossing

/-! Stopping before any other violation detects a downward crossing of the cluster radius. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- The lower barrier expectation controls a strict radial crossing whose
preceding path stays inside the other safety conditions. -/
theorem measure_dysonCluster_lowerPrefixCrossing_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b ℓ q L M : ℝ} (hab : a ≤ b) (hq : q < M)
    (A : Set Ω) (hA : MeasurableSet A) (G : ℝ → Set Ω) (r : ℝ → Ω → ℝ) (f : ℝ → ℝ)
    (hr : ∀ᵐ w ∂P, ContinuousOn (fun s => r s w) (Icc a b))
    (hUpper : ∀ s, f s ≤ M) (hBelow : ∀ s ≤ ℓ, f s ≤ q)
    (hInit : ∀ᵐ w ∂P, w ∈ A → L ≤ f (r a w)) :
    let F₀ (w : Ω) := f (r a w)
    let τ (w : Ω) := sInf ((Icc a b ∩ {s | w ∉ A ∨ w ∉ G s ∨ r s w < ℓ}) ∪ {b})
    let F (w : Ω) := f (r (τ w) w)
    Integrable F₀ P → Integrable F P → (∫ w, F₀ w ∂P) ≤ (∫ w, F w ∂P) →
    P {w | w ∈ A ∧ ∃ u ∈ Icc a b, r u w < ℓ ∧ ∀ s ∈ Icc a u, w ∈ G s} ≤
      ENNReal.ofReal (max 0 (M-L)/(M-q)) := by
  intro F₀ τ F hI₀ hI hMean
  let H : Set Ω := {w | w ∈ A ∧ ∃ u ∈ Icc a b, r u w < ℓ ∧ ∀ s ∈ Icc a u, w ∈ G s}
  have hOut : ∀ᵐ w ∂P, w ∉ A → F w = F₀ w := ae_of_all _ fun w hw => by
    let S := (Icc a b ∩ {s | w ∉ A ∨ w ∉ G s ∨ r s w < ℓ}) ∪ ({b}:Set ℝ)
    have ha : a ∈ S := Or.inl ⟨left_mem_Icc.mpr hab,Or.inl hw⟩
    have hS : ∀ s ∈ S, a ≤ s := by
      rintro s (hs | hs)
      · exact hs.1.1
      · simpa only [mem_singleton_iff.mp hs] using hab
    have he : τ w = a := le_antisymm (csInf_le ⟨a,hS⟩ ha) (le_csInf ⟨a,ha⟩ hS)
    simp only [F,F₀,he]
  have hCross : ∀ᵐ w ∂P, w ∈ H → w ∈ A ∧ F w ≤ q := by
    filter_upwards [hr] with w hw hH
    obtain ⟨hAw,u,hu,hBelowU,hPrefix⟩ := hH
    refine ⟨hAw,hBelow _ ?_⟩
    let Safe : Set ℝ := {s | w ∈ G s}
    have hApply := le_shortRange_energy_at_prefix_crossing (F := fun s => -r s w) Safe (q := -ℓ)
      hw.neg ⟨u,hu,neg_lt_neg hBelowU,hPrefix⟩
    have hId : {s | s ∉ Safe ∨ -ℓ < -r s w} = {s | w ∉ A ∨ w ∉ G s ∨ r s w < ℓ} := by
      ext s
      simp [Safe,hAw,neg_lt_neg_iff]
    rw [hId] at hApply
    exact le_of_neg_le_neg hApply
  exact measure_dysonCluster_lowerCrossing_le A H hA F₀ F hI₀ hI hq
    (ae_of_all _ fun w => hUpper _) hInit hOut hMean hCross

end LevyProbe
