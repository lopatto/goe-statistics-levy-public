module

public import Gaussian.ShortRangeCountableRestartCover
public import Gaussian.ShortRangeOriginalPositionBudget

/-! The original capped paths cannot explode before the limiting gap-exit time. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped NNReal

namespace LevyProbe

/-- Bounded adapted restarts exhaust the original cap family almost surely, with no moment
hypothesis on the start and no boundedness hypothesis on the force at time zero. -/
theorem ae_shortRange_original_positions_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    {T : ℝ≥0} (hTpos : 0 < T) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i) {N σ : ℝ} (hN : 0 < N)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hγM : Antitone γ) (hLim : Tendsto γ atTop (𝓝 0))
    (z : Ω → Fin (n+1) → ℝ) (W : Ω → DysonWindowPath (n+1) T)
    (X : ℕ → Ω → DysonWindowPath (n+1) T) (d : Ω → ℝ → Fin (n+1) → ℝ)
    (hd : ∀ w, IntervalIntegrable (d w) volume 0 T)
    (hc : ∀ (q : ℝ≥0), 0 < q → q ≤ T → ∀ w, ContinuousOn (d w) (Icc (q:ℝ) T))
    (hX : ∀ k w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N (γ k)) (z w)
      (W w+dysonWindowIntegrableSignalPrimitive (NNReal.coe_nonneg T) (hd w)) (X k w))
    (hWA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hW : ∀ (r : ℝ≥0), r ≤ T → ∀ i, ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) r i = σ*B i r w)
    (hXA : ∀ (q : ℝ≥0) (hqT : q ≤ T) k,
      Measurable[ℱ q] (fun w => X k w ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hqT⟩))
    (hFA : ∀ (q : ℝ≥0) (hq : 0 < q) (hqT : q ≤ T) (r : ℝ≥0) (hr : (r:ℝ) ≤ (T:ℝ)-(q:ℝ)),
      Measurable[ℱ (q+r)] (fun w => restrictDysonWindowPath hr
        (dysonWindowRestartForce (show (q:ℝ) ≤ T by exact_mod_cast hqT) (hc q hq hqT w))))
    (hz : ∀ᵐ w ∂P, StrictMono (z w)) :
    let hT := NNReal.coe_nonneg T
    let τ (k : ℕ) (w : Ω) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k w)
    let x (k : ℕ) (w : Ω) := extendDysonWindowPath hT (X k w)
    (∀ w, Monotone (fun k => τ k w)) →
    (∀ {k l}, k ≤ l → ∀ w, EqOn (x k w) (x l w) (Icc 0 (τ k w))) →
    ∀ᵐ w ∂P, ∃ R > 0, ∀ k t, t ∈ Ico 0 (τ k w) → ∀ i, |x k w t i| ≤ R := by
  intro hT τ x hτ hCons
  have hUpper (k : ℕ) (w : Ω) : τ k w ≤ (T:ℝ) :=
    (dysonWindowFirstHit_mem_Icc hT (isClosed_dysonAdjacentGapBadSet n (γ k)) (X k w)).2
  have hPos : ∀ᵐ w ∂P, ∃ k, 0 < τ k w := by
    filter_upwards [hz] with w hw
    exact exists_shortRange_cap_positive_lifetime (show 0 < (T:ℝ) by exact_mod_cast hTpos)
      γ hLim (z w) hw (fun k => X k w) (fun k => (hX k w).initial)
  let qObs (q : ℝ≥0) (k : ℕ) (w : Ω) := x k w q
  let E (w : Ω) := ∃ R > 0, ∀ k t, t ∈ Ico 0 (τ k w) → ∀ i, |x k w t i| ≤ R
  apply ae_of_shortRange_countable_restart_cover τ qObs d E hUpper hPos
  · intro q hq hqT
    exact hc q.val (by exact_mod_cast hq) (by exact_mod_cast hqT)
  · intro q k L M
    by_cases hq : 0 < (q.val:ℝ)
    · by_cases hqT : (q.val:ℝ) ≤ T
      · have hQ : 0 < q.val := by exact_mod_cast hq
        have hQT : q.val ≤ T := by exact_mod_cast hqT
        have h := ae_shortRange_original_positions_bounded_on_restart hB hQT J hSym hNo hN
          (show 0 ≤ (M:ℝ) by positivity) (show 0 ≤ (L:ℝ) by positivity) γ hγ hγM k z W X d hd
          (hc q.val hQ hQT) hX hWA hW (hXA q.val hQT k) (hFA q.val hQ hQT) hτ hCons
        filter_upwards [h] with w hw _ hqw hCap hD
        apply hw hqw _ hD
        intro i
        have hh := hCap i
        change |extendDysonWindowPath hT (X k w) (q.val:ℝ) i| ≤ L at hh
        rw [extendDysonWindowPath_of_mem hT _ ⟨(NNReal.coe_nonneg q.val),hqT⟩] at hh
        exact hh
      · exact ae_of_all P fun w _ hw => False.elim (hqT (hw.le.trans (hUpper k w)))
    · exact ae_of_all P fun _ hw => False.elim (hq hw)

end LevyProbe
