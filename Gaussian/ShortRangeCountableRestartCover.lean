module

public import Gaussian.ShortRangeCountableRestarts

/-! Countable localization includes every path with a positive cap lifetime. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- A conclusion on every fixed rational, label-cap and force-cap localization holds almost
surely for all paths with a positive cap lifetime and locally continuous external forcing. -/
theorem ae_of_shortRange_countable_restart_cover {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {T : ℝ} (τ : ℕ → Ω → ℝ) (z : ℝ≥0 → ℕ → Ω → Fin n → ℝ)
    (d : Ω → ℝ → Fin n → ℝ) (E : Ω → Prop)
    (hT : ∀ k w, τ k w ≤ T) (hτ : ∀ᵐ w ∂P, ∃ k, 0 < τ k w)
    (hc : ∀ (q : dysonRationalRestartTimes), 0 < (q.val:ℝ) → (q.val:ℝ) ≤ T →
      ∀ w, ContinuousOn (d w) (Icc (q.val:ℝ) T))
    (hLoc : ∀ (q : dysonRationalRestartTimes) (k L M : ℕ), ∀ᵐ w ∂P,
      0 < (q.val:ℝ) → (q.val:ℝ) < τ k w →
      (∀ i, |z q.val k w i| ≤ L) → (∀ t ∈ Icc (q.val:ℝ) T, ∀ i, |d w t i| ≤ M) → E w) :
    ∀ᵐ w ∂P, E w := by
  have hAll : ∀ᵐ w ∂P, ∀ (q : dysonRationalRestartTimes) (k L M : ℕ),
      0 < (q.val:ℝ) → (q.val:ℝ) < τ k w →
      (∀ i, |z q.val k w i| ≤ L) → (∀ t ∈ Icc (q.val:ℝ) T, ∀ i, |d w t i| ≤ M) → E w :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun k => ae_all_iff.mpr fun L => ae_all_iff.mpr (hLoc q k L)
  filter_upwards [hτ,hAll] with w hw hAw
  obtain ⟨k,hk⟩ := hw
  obtain ⟨q,hq,hqk⟩ := exists_dysonRationalRestartTime_between hk
  have hqT : (q.val:ℝ) ≤ T := hqk.le.trans (hT k w)
  obtain ⟨L,M,hZ,hD⟩ := exists_nat_shortRange_restart_caps hqT (z q.val k w) (hc q hq hqT w)
  exact hAw q k L M hq hqk hZ hD

end LevyProbe
