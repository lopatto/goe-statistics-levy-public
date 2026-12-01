module

public import Gaussian.ShortRangeCappedClusterExhaustion
public import Gaussian.ShortRangeAdaptedCappedPrefix

/-! Construct the coherent capped family whose cluster cannot cross all lower radii. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- Under adapted bounded forcing, all the nested capped solutions can be chosen measurably
with the same initial state, and their common pre-exit cluster cannot cross every lower radius. -/
theorem exists_shortRange_adaptedCappedClusterFamily
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} (T : ℝ≥0) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (A : Finset (Fin (n+1))) {i j : A} (hPair : j.val ∈ J i.val)
    {N ξ M K c d U : ℝ} (hN : 0 < N) (hξ : 0 < ξ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hc : 0 ≤ c) (hd : 0 < d) (hdU : d ≤ U)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hγM : Antitone γ)
    (z : Ω → Fin (n+1) → ℝ) (W F : Ω → DysonWindowPath (n+1) T)
    (Δ : ℝ≥0 → ℝ≥0 → Ω → A → ℝ) (hz : Measurable[ℱ 0] z)
    (hWA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hFA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (F w)))
    (hW : ∀ (u w : ℝ≥0), u ≤ w → w ≤ T → ∀ i : A, ∀ᵐ p ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W p) w i.val-
        extendDysonWindowPath (NNReal.coe_nonneg T) (W p) u i.val = Δ u w p i)
    (hInc : ∀ (u w : ℝ≥0) (h : u ≤ w), w ≤ T →
      HasLaw (Δ u w) (Measure.pi fun _ : A => gaussianReal 0
        ⟨(2/N)*((w:ℝ)-(u:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))⟩) P ∧
      Indep (MeasurableSpace.comap (Δ u w) inferInstance) (ℱ u) P)
    (hForce : ∀ w (s : Icc (0:ℝ) (T:ℝ)) i, |F w s i| ≤ M) :
    let hT := NNReal.coe_nonneg T
    let M' := N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*ξ⁻¹)+M
    let Q := 2*(Real.sqrt (Fintype.card A:ℝ)*M')
    let r (p : Fin (n+1) → ℝ) := dysonClusterRadiusSq (fun a : A => p a.val)
    let A₀ := {w | d ≤ r (z w)}
    (4*Q ≤ c*(2/N)) → (∀ δ ≤ U, Q*Real.sqrt δ ≤ (2/N)/2) →
    ∃ X : ℕ → Ω → DysonWindowPath (n+1) T,
      (∀ k w, AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N (γ k)) (z w)
        (dysonWindowForcedSignal hT (W w) (F w)) (X k w)) ∧
      let x (k : ℕ) (u : ℝ) (w : Ω) := extendDysonWindowPath hT (X k w) u
      let τ (k : ℕ) (w : Ω) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k w)
      P {w | ∀ ℓ ∈ Ioo 0 d, ∃ k, w ∈ A₀ ∧ ∃ u ∈ Icc (0:ℝ) T, r (x k u w) < ℓ ∧
        ∀ v ∈ Icc (0:ℝ) u, v ≤ τ k w ∧ x k v w ∈ dysonClusterCappedConfig A 0 ξ K U} = 0 := by
  intro hT M' Q r A₀ hComp hSmall
  let p (w : Ω) := (z w,dysonWindowForcedSignal hT (W w) (F w))
  obtain ⟨_,Y,_,_,hSol,hNested⟩ := exists_shortRangeCappedWindowFamily hT J hN hγ hγM
  let X (k : ℕ) (w : Ω) := Y k (p w)
  have hX (k : ℕ) (w : Ω) : AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N (γ k)) (z w)
      (dysonWindowForcedSignal hT (W w) (F w)) (X k w) := hSol k (p w)
  have hXA (k : ℕ) (u : ℝ≥0) (hu : u ≤ T) : Measurable[ℱ u] (fun w =>
      restrictDysonWindowPath (show (u:ℝ) ≤ T by exact_mod_cast hu) (X k w)) := by
    let Lcap : ℝ≥0 := ⟨N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*(γ k)⁻¹),by have h := hγ k; positivity⟩
    have hL (x : Fin (n+1) → ℝ) : ‖shortRangeCappedRepulsion J N (γ k) x‖ ≤ Lcap :=
      norm_shortRangeCappedRepulsion_le J hN (hγ k) x
    exact AdditiveDriftWindowSolves.measurable_prefix_of_adapted_forcing
      (lipschitzWith_shortRangeCappedRepulsion J hN (hγ k)) hL z W F (X k) (hX k) hz hWA hFA u hu
  refine ⟨X,hX,?_⟩
  apply measure_shortRange_cappedCluster_crosses_all_levels_eq_zero T J hSym hNo A hPair hN hξ
    hM hK hc hd hdU γ hγ z W F X Δ hX hz hXA hFA hW hInc hForce hComp hSmall
  · exact fun w => (hNested (p w)).1
  · intro k l hkl w
    exact (hNested (p w)).2.1 hkl

end LevyProbe
