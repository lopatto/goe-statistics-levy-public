module

public import Gaussian.ShortRangeCappedPositionBound
public import Gaussian.DysonRankMeasurableDriver

/-! Adapted capped trajectories on the bounded initial and forcing restart windows. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- Any capped solution is adapted when its initial vector is measurable at zero and its
noise and forcing prefixes are adapted. -/
theorem AdditiveDriftWindowSolves.measurable_extend_of_adapted_forcing {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {T : ℝ≥0}
    {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0}
    (hR : LipschitzWith K R) (hL : ∀ x, ‖R x‖ ≤ L)
    (z : Ω → Fin n → ℝ) (W F X : Ω → DysonWindowPath n T)
    (hX : ∀ w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) R (z w)
      (dysonWindowForcedSignal (NNReal.coe_nonneg T) (W w) (F w)) (X w))
    (hz : Measurable[ℱ 0] z)
    (hW : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hF : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (F w)))
    (s : ℝ≥0) : Measurable[ℱ s] (fun w => extendDysonWindowPath (NNReal.coe_nonneg T) (X w) s) := by
  apply measurable_extendDysonWindowPath_of_adapted_prefix X _ s
  intro r hr
  let h : (r:ℝ) ≤ T := by exact_mod_cast hr
  obtain ⟨G,hG,hAgree⟩ := exists_measurable_additiveDriftWindowSolution_forced_prefix (NNReal.coe_nonneg r) hR hL
  have hz' : Measurable[ℱ r] z := hz.mono (ℱ.mono zero_le) le_rfl
  have h := hG.comp (hz'.prodMk ((hW r hr).prodMk (hF r hr)))
  have he : (fun w => restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w)) =
      fun w => G (z w,restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w),
        restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (F w)) :=
    funext fun w => hAgree (show (r:ℝ) ≤ T by exact_mod_cast hr) (hX w)
  rw [he]
  exact h

/-- For any nested family started from a bounded vector and driven by a bounded force, the
positions are bounded almost surely uniformly through all the cap exits. -/
theorem ae_shortRange_capped_positions_bounded_of_adapted_forcing {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (T : ℝ≥0) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    {N σ M L : ℝ} (hN : 0 < N) (hM : 0 ≤ M)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k)
    (z : Ω → Fin (n+1) → ℝ) (W F : Ω → DysonWindowPath (n+1) T)
    (X : ℕ → Ω → DysonWindowPath (n+1) T)
    (hX : ∀ k w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N (γ k)) (z w)
      (dysonWindowForcedSignal (NNReal.coe_nonneg T) (W w) (F w)) (X k w))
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
    let x (k : ℕ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (X k w)
    let τ (k : ℕ) (w : Ω) := dysonWindowFirstHit (NNReal.coe_nonneg T) (dysonAdjacentGapBadSet n (γ k)) (X k w)
    (∀ w, Monotone (fun k => τ k w)) →
    (∀ {k l : ℕ}, k ≤ l → ∀ w t, t ∈ Ico 0 (τ k w) → x k w t = x l w t) →
    ∀ᵐ w ∂P, ∃ R > 0, ∀ k t, t ∈ Ico 0 (τ k w) → ∀ i, |x k w t i| ≤ R := by
  intro x τ hτ hAgree
  let K := 1+M^2+σ^2+((n+1:ℕ):ℝ)/N
  let C := Real.exp (K*(T:ℝ))*(((n+1:ℕ):ℝ)*(1+L^2))
  have hC : 0 ≤ C := by unfold C; positivity
  have hfA := fun s => measurable_extendDysonWindowPath_of_adapted_prefix F hFA s
  refine ae_shortRange_positions_bounded_before_nested_caps x τ hC hτ hAgree ?_
  intro R hR k
  let Lcap : ℝ≥0 := ⟨N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*(γ k)⁻¹),by have h := hγ k; positivity⟩
  have hL (x : Fin (n+1) → ℝ) : ‖shortRangeCappedRepulsion J N (γ k) x‖ ≤ Lcap :=
    norm_shortRangeCappedRepulsion_le J hN (hγ k) x
  have hMeas := AdditiveDriftWindowSolves.measurable_extend_of_adapted_forcing
    (lipschitzWith_shortRangeCappedRepulsion J hN (hγ k)) hL z W F (X k) (hX k) hz hWA hFA
  exact measure_shortRange_cappedWindow_position_before_exit_le hB T J hSym hNo hN (hγ k) hM
    z W F (X k) (hX k) hMeas hfA hW hFor hInit hR

end LevyProbe
