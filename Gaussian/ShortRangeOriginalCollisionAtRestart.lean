module

public import Gaussian.DysonCappedClusterFamily
public import Gaussian.DysonClusterRestartCrossings
public import Gaussian.ShortRangeOriginalPositionBudget

/-! A localized original collision would cross every small radius on a bounded restart. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace LevyProbe

/-- At fixed restart time, coarse cap, force cap and cluster localization, the original
uncut path cannot approach a zero cluster radius across all safe capped prefixes. -/
theorem ae_shortRange_no_cluster_collision_on_restart {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {q T : ℝ≥0} (hqT : q ≤ T) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (A : Finset (Fin (n+1))) {i j : A} (hPair : j.val ∈ J i.val)
    {N ξ M L K c e U : ℝ} (hN : 0 < N) (hξ : 0 < ξ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (he : 0 < e) (heU : e ≤ U)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hγM : Antitone γ) (k₀ : ℕ)
    (z : Ω → Fin (n+1) → ℝ) (W : Ω → DysonWindowPath (n+1) T)
    (X : ℕ → Ω → DysonWindowPath (n+1) T) (d : Ω → ℝ → Fin (n+1) → ℝ)
    (hd : ∀ w, IntervalIntegrable (d w) volume 0 T) (hC : ∀ w, ContinuousOn (d w) (Icc (q:ℝ) T))
    (hX : ∀ k w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N (γ k)) (z w)
      (W w+dysonWindowIntegrableSignalPrimitive (NNReal.coe_nonneg T) (hd w)) (X k w))
    (hWA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hXA : Measurable[ℱ q] (fun w => X k₀ w ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hqT⟩))
    (hFA : ∀ (r : ℝ≥0) (hr : (r:ℝ) ≤ (T:ℝ)-(q:ℝ)), Measurable[ℱ (q+r)] (fun w =>
      restrictDysonWindowPath hr (dysonWindowRestartForce (show (q:ℝ) ≤ T by exact_mod_cast hqT) (hC w))))
    (Δ : ℝ≥0 → ℝ≥0 → Ω → A → ℝ)
    (hInc : ∀ (a b : ℝ≥0) (hab : a ≤ b), (b:ℝ) ≤ (T:ℝ)-(q:ℝ) →
      HasLaw (Δ a b) (Measure.pi fun _ : A => gaussianReal 0
        ⟨(2/N)*((b:ℝ)-(a:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))⟩) P ∧
      Indep (MeasurableSpace.comap (Δ a b) inferInstance) (ℱ (q+a)) P)
    (hW : ∀ (a b : ℝ≥0), a ≤ b → (b:ℝ) ≤ (T:ℝ)-(q:ℝ) → ∀ i : A, ∀ᵐ w ∂P,
      let hq := NNReal.coe_nonneg q
      let hqT' := (show (q:ℝ) ≤ (T:ℝ) by exact_mod_cast hqT)
      let W' := translateDysonWindowPath hq hqT' (W w)
      extendDysonWindowPath (sub_nonneg.mpr hqT') W' b i.val-
        extendDysonWindowPath (sub_nonneg.mpr hqT') W' a i.val = Δ a b w i) :
    let hT := NNReal.coe_nonneg T
    let M' := N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*ξ⁻¹)+M
    let Q := 2*(Real.sqrt (Fintype.card A:ℝ)*M')
    let r (p : Fin (n+1) → ℝ) := dysonClusterRadiusSq (fun a : A => p a.val)
    let τ (k : ℕ) (w : Ω) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k w)
    let x (k : ℕ) (w : Ω) := extendDysonWindowPath hT (X k w)
    (4*Q ≤ c*(2/N)) → (∀ δ ≤ U, Q*Real.sqrt δ ≤ (2/N)/2) →
    (∀ w, Monotone (fun k => τ k w)) →
    (∀ {k l}, k ≤ l → ∀ w, EqOn (x k w) (x l w) (Icc 0 (τ k w))) →
    ∀ᵐ w ∂P, (q:ℝ) < τ k₀ w →
      (∀ i, |X k₀ w ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hqT⟩ i| ≤ L) →
      (∀ t ∈ Icc (q:ℝ) T, ∀ i, |d w t i| ≤ M) →
      e ≤ r (X k₀ w ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hqT⟩) →
      ¬∃ σ ∈ Ioc (q:ℝ) T, ∃ Z : ℝ → Fin (n+1) → ℝ,
        (∀ t < σ, ∃ k, t < τ k w) ∧
        (∀ k, EqOn Z (x k w) (Ico 0 (τ k w))) ∧
        Tendsto (r ∘ Z) (𝓝[<] σ) (𝓝 0) ∧
        ∀ s ∈ Ico (q:ℝ) σ, Z s ∈ dysonClusterCappedConfig A 0 ξ K U := by
  intro hT M' Q r τ x hComp hSmall hτ hCons
  let hq := NNReal.coe_nonneg q
  let hqT' : (q:ℝ) ≤ T := NNReal.coe_le_coe.mpr hqT
  let T' : ℝ≥0 := ⟨(T:ℝ)-(q:ℝ),sub_nonneg.mpr hqT'⟩
  let hShift : Monotone (fun t : ℝ≥0 => q+t) := monotone_id.const_add q
  let ℱ' := ℱ.comp hShift
  have hF' (t : ℝ≥0) : ℱ' t = ℱ (q+t) := ℱ.comp_apply hShift t
  let z₀ (w : Ω) := X k₀ w ⟨q,hq,hqT'⟩
  let z' (w : Ω) := dysonRestartClamp hL (z₀ w)
  let W' (w : Ω) : DysonWindowPath (n+1) T' := translateDysonWindowPath hq hqT' (W w)
  let F₀ (w : Ω) : DysonWindowPath (n+1) T' := dysonWindowRestartForce hqT' (hC w)
  let F (w : Ω) : DysonWindowPath (n+1) T' := dysonWindowClippedForce hM (F₀ w)
  have hz' : Measurable[ℱ' 0] z' := by
    rw [hF' 0,add_zero]
    exact (dysonRestartClamp hL).continuous.measurable.comp hXA
  have hWA' (u : ℝ≥0) (hu : u ≤ T') : Measurable[ℱ' u] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (W' w)) := by
    rw [hF' u]
    exact measurable_restartDysonWindowPath_prefix hqT W hWA u (NNReal.coe_le_coe.mpr hu)
  have hFA' (u : ℝ≥0) (hu : u ≤ T') : Measurable[ℱ' u] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hu) (F w)) := by
    rw [hF' u]
    exact measurable_clippedDysonWindowForce_prefix hM _ F₀ (hFA u (NNReal.coe_le_coe.mpr hu))
  have hForce (w : Ω) (t : Icc (0:ℝ) (T':ℝ)) (i : Fin (n+1)) : |F w t i| ≤ M :=
    abs_dysonWindowClippedForce_le hM (F₀ w) t i
  have hW' (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T') (i : A) : ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T') (W' w) b i.val-
        extendDysonWindowPath (NNReal.coe_nonneg T') (W' w) a i.val = Δ a b w i :=
    hW a b hab (NNReal.coe_le_coe.mpr hb) i
  have hI' (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T') :
      HasLaw (Δ a b) (Measure.pi fun _ : A => gaussianReal 0
        ⟨(2/N)*((b:ℝ)-(a:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))⟩) P ∧
      Indep (MeasurableSpace.comap (Δ a b) inferInstance) (ℱ' a) P := by
    rw [hF' a]
    exact hInc a b hab (NNReal.coe_le_coe.mpr hb)
  obtain ⟨Y,hY,hNull⟩ := exists_shortRange_adaptedCappedClusterFamily T' J hSym hNo A hPair hN hξ
    hM hK hc he heU γ hγ hγM z' W' F Δ hz' hWA' hFA' hW' hI' hForce hComp hSmall
  let Bad (w : Ω) := ∀ ℓ ∈ Ioo 0 e, ∃ k, e ≤ r (z' w) ∧
    ∃ u ∈ Icc (0:ℝ) (T':ℝ), r (extendDysonWindowPath (NNReal.coe_nonneg T') (Y k w) u) < ℓ ∧
      ∀ v ∈ Icc (0:ℝ) u,
        v ≤ dysonWindowFirstHit (NNReal.coe_nonneg T') (dysonAdjacentGapBadSet n (γ k)) (Y k w) ∧
        extendDysonWindowPath (NNReal.coe_nonneg T') (Y k w) v ∈ dysonClusterCappedConfig A 0 ξ K U
  have hAE : ∀ᵐ w ∂P, ¬ Bad w := by
    rw [ae_iff]
    simpa only [not_not] using (show P {w | Bad w} = 0 from hNull)
  filter_upwards [hAE] with w hw hq₀ hStart hD hR
  rintro ⟨σ,hσ,Z,hCover,hAgree,hZero,hSafe⟩
  apply hw
  intro ℓ hℓ
  have hRestart (k : ℕ) (hk : k₀ ≤ k) : (q:ℝ) ≤ τ k w ∧
      translateDysonWindowPath hq hqT' (X k w) = Y k w := by
    have hEq := hCons hk w (show (q:ℝ) ∈ Icc 0 (τ k₀ w) from ⟨hq,hq₀.le⟩)
    change extendDysonWindowPath hT (X k₀ w) q = extendDysonWindowPath hT (X k w) q at hEq
    rw [extendDysonWindowPath_of_mem hT _ ⟨hq,hqT'⟩,extendDysonWindowPath_of_mem hT _ ⟨hq,hqT'⟩] at hEq
    exact ⟨hq₀.le.trans (hτ w hk),translate_capped_solution_eq_of_restart_bounds hq hqT' J hN (hγ k)
      hM hL (hd w) (hC w) (hX k w) (hY k w) hEq.symm hStart hD⟩
  have hFine (t : ℝ) (ht : t < σ) : ∃ k ≥ k₀, t < τ k w := by
    obtain ⟨k,hk⟩ := hCover t ht
    exact ⟨max k₀ k,le_max_left _ _,hk.trans_le (hτ w (le_max_right _ _))⟩
  obtain ⟨k,u,hu,hLow,hPrefix⟩ := exists_shortRange_restartCluster_crossing_of_leftLimit
    hq hσ.1 hσ.2 A γ k₀ Z (fun k => X k w) (fun k => Y k w)
    hFine hAgree hRestart hZero hSafe ℓ hℓ.1
  have hR' : e ≤ r (z' w) := by
    change e ≤ r (dysonRestartClamp hL (z₀ w))
    rw [dysonRestartClamp_eq hL hStart]
    exact hR
  exact ⟨k,hR',u,hu,hLow,hPrefix⟩

end LevyProbe
