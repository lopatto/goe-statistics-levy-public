module

public import Gaussian.ShortRangeRestartedPositionTransfer

/-! A bounded restarted family exists measurably and supplies all coarse-cap continuation bounds. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- From adapted bounded inputs, construct the nested restarted caps and bound their positions. -/
theorem exists_shortRange_adaptedCappedPositionFamily {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (T : ℝ≥0) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    {N σ M L : ℝ} (hN : 0 < N) (hM : 0 ≤ M)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hγM : Antitone γ)
    (z : Ω → Fin (n+1) → ℝ) (W F : Ω → DysonWindowPath (n+1) T)
    (hz : Measurable[ℱ 0] z)
    (hWA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hFA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (F w)))
    (hW : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) b i-
        extendDysonWindowPath (NNReal.coe_nonneg T) (W w) a i = σ*(B i b w-B i a w))
    (hFor : ∀ w (s : Icc (0:ℝ) (T:ℝ)) i, |F w s i| ≤ M)
    (hInit : ∀ w i, |z w i| ≤ L) :
    ∃ X : ℕ → Ω → DysonWindowPath (n+1) T,
      (∀ k w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N (γ k)) (z w)
        (dysonWindowForcedSignal (NNReal.coe_nonneg T) (W w) (F w)) (X k w)) ∧
      (∀ᵐ w ∂P, ∃ R > 0, ∀ k t,
        t ∈ Ico 0 (dysonWindowFirstHit (NNReal.coe_nonneg T) (dysonAdjacentGapBadSet n (γ k)) (X k w)) →
          ∀ i, |extendDysonWindowPath (NNReal.coe_nonneg T) (X k w) t i| ≤ R) := by
  let hT := NNReal.coe_nonneg T
  let p (w : Ω) := (z w,dysonWindowForcedSignal hT (W w) (F w))
  obtain ⟨_,Y,_,_,hSol,hNested⟩ := exists_shortRangeCappedWindowFamily hT J hN hγ hγM
  let X (k : ℕ) (w : Ω) := Y k (p w)
  have hX (k : ℕ) (w : Ω) : AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N (γ k)) (z w)
      (dysonWindowForcedSignal hT (W w) (F w)) (X k w) := hSol k (p w)
  refine ⟨X,hX,?_⟩
  apply ae_shortRange_capped_positions_bounded_of_adapted_forcing hB T J hSym hNo hN hM γ hγ
      z W F X hX hz hWA hFA hW hFor hInit
  · exact fun w => (hNested (p w)).1
  · intro k l hkl w t ht
    exact (hNested (p w)).2.1 hkl ⟨ht.1,ht.2.le⟩

end LevyProbe
