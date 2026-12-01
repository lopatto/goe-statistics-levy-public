module

public import Gaussian.ShortRangeCappedClusterCrossing
public import Gaussian.DysonClusterCrossingGuardTransfer
public import Gaussian.DysonClusterNestedCrossings

/-! The uniform logarithmic barrier survives the exhaustion over all adjacent-gap caps. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal ENNReal

namespace LevyProbe

/-- For fixed exterior, position, force and radial cutoffs, crossing all lower levels before
any of the nested cap exits is a null event. -/
theorem measure_shortRange_cappedCluster_crosses_all_levels_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} (T : ℝ≥0) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (A : Finset (Fin (n+1))) {i j : A} (hPair : j.val ∈ J i.val)
    {N ξ M K c d U : ℝ} (hN : 0 < N) (hξ : 0 < ξ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hc : 0 ≤ c) (hd : 0 < d) (hdU : d ≤ U)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k)
    (z : Ω → Fin (n+1) → ℝ) (W F : Ω → DysonWindowPath (n+1) T)
    (X : ℕ → Ω → DysonWindowPath (n+1) T) (Δ : ℝ≥0 → ℝ≥0 → Ω → A → ℝ)
    (hX : ∀ k w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N (γ k)) (z w)
      (dysonWindowForcedSignal (NNReal.coe_nonneg T) (W w) (F w)) (X k w))
    (hz : Measurable[ℱ 0] z)
    (hXA : ∀ k (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X k w)))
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
    let x (k : ℕ) (u : ℝ) (w : Ω) := extendDysonWindowPath hT (X k w) u
    let r (p : Fin (n+1) → ℝ) := dysonClusterRadiusSq (fun a : A => p a.val)
    let τ (k : ℕ) (w : Ω) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k w)
    let G (p : Fin (n+1) → ℝ) := p ∈ dysonClusterCappedConfig A 0 ξ K U
    let A₀ := {w | d ≤ r (z w)}
    (4*Q ≤ c*(2/N)) → (∀ δ ≤ U, Q*Real.sqrt δ ≤ (2/N)/2) →
    (∀ w, Monotone (fun k => τ k w)) →
    (∀ {k l : ℕ}, k ≤ l → ∀ w, EqOn (fun u => x k u w) (fun u => x l u w) (Icc 0 (τ k w))) →
    P {w | ∀ ℓ ∈ Ioo 0 d, ∃ k, w ∈ A₀ ∧ ∃ u ∈ Icc (0:ℝ) T, r (x k u w) < ℓ ∧
      ∀ v ∈ Icc (0:ℝ) u, v ≤ τ k w ∧ G (x k v w)} = 0 := by
  intro hT M' Q x r τ G A₀ hComp hSmall hτ hEq
  let B := dysonClusterLogSqrt c (2*U)
  let C := max 0 (B-dysonClusterLogSqrt c d)
  refine measure_eq_zero_of_dysonCluster_nestedCrossings (C:=C) (M:=B) (c:=c) (s:=0) (t:=(T:ℝ))
    le_rfl hd hc (le_max_left _ _) A₀ _ x τ r (fun _ _ p => G p) hτ hEq ?_ ?_
  · intro ℓ hℓ
    exact ae_of_all P fun _ h => h ℓ hℓ
  · intro ℓ hℓ _ k
    have hBound := measure_shortRange_cappedCluster_crossing_le T J hSym hNo A hPair hN (hγ k) hξ
      hM hK hc hℓ.1 hℓ.2 hdU z W F (X k) Δ (hX k) hz (hXA k) hFA hW hInc hForce hComp hSmall
    refine (measure_mono ?_).trans hBound
    intro w hw
    obtain ⟨hwA,u,hu,hLow,hGuard⟩ := hw
    have hInit : d ≤ dysonClusterRadiusSq (fun a : A => X k w ⟨0,left_mem_Icc.2 hT⟩ a.val) := by
      rw [(hX k w).initial]
      exact hwA
    exact ⟨hwA,u,hu,hLow,shortRange_cluster_crossing_closed_guard hT A hℓ.2 (X k) hu hInit hLow hGuard⟩

end LevyProbe
