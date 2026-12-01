module

public import Gaussian.ShortRangeOriginalCollisionAtRestart
public import Gaussian.ShortRangeOriginalNonexplosion
public import Gaussian.ShortRangeCollisionLocalization
public import Gaussian.ShortRangeFailedCapsCollision

/-! Almost-sure survival of a capped shortened Dyson family on its original time window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace LevyProbe

/-- A simple start, adapted integrable force with continuous positive-time restrictions,
and the actual joint Gaussian increments suffice for some cap to survive to the horizon. -/
theorem ae_shortRange_cappedFamily_survives {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    {T : ℝ≥0} (hTpos : 0 < T) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (hAdj : ∀ i : Fin n, i.succ ∈ J i.castSucc) {N σ₀ : ℝ} (hN : 0 < N)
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
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) r i = σ₀*B i r w)
    (hXA : ∀ (q : ℝ≥0) (hqT : q ≤ T) k,
      Measurable[ℱ q] (fun w => X k w ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hqT⟩))
    (hFA : ∀ (q : ℝ≥0) (hq : 0 < q) (hqT : q ≤ T) (r : ℝ≥0) (hr : (r:ℝ) ≤ (T:ℝ)-(q:ℝ)),
      Measurable[ℱ (q+r)] (fun w => restrictDysonWindowPath hr
        (dysonWindowRestartForce (show (q:ℝ) ≤ T by exact_mod_cast hqT) (hc q hq hqT w))))
    (hJoint : ∀ (A : Finset (Fin (n+1))) (q a b : ℝ≥0) (hab : a ≤ b),
      let Δ (w : Ω) (i : A) := σ₀*(B i.val (q+b) w-B i.val (q+a) w)
      HasLaw Δ (Measure.pi fun _ : A => gaussianReal 0
        ⟨(2/N)*((b:ℝ)-(a:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))⟩) P ∧
      Indep (MeasurableSpace.comap Δ inferInstance) (ℱ (q+a)) P)
    (hz : ∀ᵐ w ∂P, StrictMono (z w)) :
    let hT := NNReal.coe_nonneg T
    let τ (k : ℕ) (w : Ω) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k w)
    let x (k : ℕ) (w : Ω) := extendDysonWindowPath hT (X k w)
    (∀ w, Monotone (fun k => τ k w)) →
    (∀ {k l}, k ≤ l → ∀ w, EqOn (x k w) (x l w) (Icc 0 (τ k w))) →
    ∀ᵐ w ∂P, ∃ k, τ k w = (T:ℝ) := by
  classical
  intro hT τ x hτ hCons
  have hBnd := ae_shortRange_original_positions_bounded hB hTpos J hSym hNo hN γ hγ hγM hLim
    z W X d hd hc hX hWA hW hXA hFA hz hτ hCons
  have hUpper (k : ℕ) (w : Ω) : τ k w ≤ (T:ℝ) :=
    (dysonWindowFirstHit_mem_Icc hT (isClosed_dysonAdjacentGapBadSet n (γ k)) (X k w)).2
  let cut (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  have hCut (m : ℕ) : 0 < cut m := by unfold cut; positivity
  let Q (A : Finset (Fin (n+1))) (M p : ℕ) :=
    2*(Real.sqrt (Fintype.card A:ℝ)*(N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*(cut p)⁻¹)+(M:ℝ)))
  have hParams (A : Finset (Fin (n+1))) (M p : ℕ) :=
    exists_dysonCluster_barrier_parameters (show 0 < 2/N by positivity)
      (show 0 ≤ Q A M p by have hp := hCut p; unfold Q; positivity)
  choose U hU c hc₁ hComp hSmall using hParams
  let Radius (A : Finset (Fin (n+1))) (v : Fin (n+1) → ℝ) := dysonClusterRadiusSq (fun a : A => v a.val)
  let Good (q : dysonRationalRestartTimes) (A : Finset (Fin (n+1))) (i : Fin n)
      (M K p m k : ℕ) (w : Ω) : Prop :=
    i.castSucc ∈ A → i.succ ∈ A → 0 < (q.val:ℝ) → (q.val:ℝ) ≤ T → cut m ≤ U A M p →
      (q.val:ℝ) < τ k w → (∀ j, |x k w (q.val:ℝ) j| ≤ K) →
      (∀ t ∈ Icc (q.val:ℝ) T, ∀ j, |d w t j| ≤ M) → cut m ≤ Radius A (x k w (q.val:ℝ)) →
      ¬∃ σ ∈ Ioc (q.val:ℝ) T, ∃ Z : ℝ → Fin (n+1) → ℝ,
        (∀ t < σ, ∃ k, t < τ k w) ∧ (∀ k, EqOn Z (x k w) (Ico 0 (τ k w))) ∧
        Tendsto (Radius A ∘ Z) (𝓝[<] σ) (𝓝 0) ∧
        ∀ t ∈ Ico (q.val:ℝ) σ, Z t ∈ dysonClusterCappedConfig A 0 (cut p) K (U A M p)
  have hLoc (q : dysonRationalRestartTimes) (A : Finset (Fin (n+1))) (i : Fin n)
      (M K p m k : ℕ) : ∀ᵐ w ∂P, Good q A i M K p m k w := by
    by_cases h : i.castSucc ∈ A ∧ i.succ ∈ A ∧ 0 < (q.val:ℝ) ∧ (q.val:ℝ) ≤ T ∧ cut m ≤ U A M p
    · obtain ⟨hi,hj,hq,hqT,hm⟩ := h
      let a : A := ⟨i.castSucc,hi⟩
      let b : A := ⟨i.succ,hj⟩
      have hab : b.val ∈ J a.val := hAdj i
      have hQ : 0 < q.val := by exact_mod_cast hq
      have hQT : q.val ≤ T := NNReal.coe_le_coe.mp hqT
      let Δ (u v : ℝ≥0) (w : Ω) (j : A) := σ₀*(B j.val (q.val+v) w-B j.val (q.val+u) w)
      let W' (w : Ω) := translateDysonWindowPath (NNReal.coe_nonneg q.val) hqT (W w)
      have hNoise (u v : ℝ≥0) (huv : u ≤ v) (hv : (v:ℝ) ≤ (T:ℝ)-(q.val:ℝ)) (j : A) : ∀ᵐ w ∂P,
          extendDysonWindowPath (sub_nonneg.mpr hqT) (W' w) v j.val-
            extendDysonWindowPath (sub_nonneg.mpr hqT) (W' w) u j.val = Δ u v w j :=
        (ae_extend_translateDysonWindowPath_sub_eq_brownian hQT hW u v huv hv j.val).mono
          (fun w h => h.trans (by unfold Δ; rw [sub_sub_sub_cancel_right]))
      have hE := ae_shortRange_no_cluster_collision_on_restart hQT J hSym hNo A hab hN (hCut p)
        (show 0 ≤ (M:ℝ) by positivity) (show 0 ≤ (K:ℝ) by positivity) (show 0 ≤ (K:ℝ) by positivity)
        (hc₁ A M p) (hCut m) hm γ hγ hγM k z W X d hd (hc q.val hQ hQT) hX hWA
        (hXA q.val hQT k) (hFA q.val hQ hQT) Δ (fun u v huv _ => hJoint A q.val u v huv) hNoise
        (hComp A M p) (hSmall A M p) hτ hCons
      filter_upwards [hE] with w hw _ _ _ _ _ hBefore hInit hForce hRad
      have hEq : x k w (q.val:ℝ) = X k w ⟨q.val,NNReal.coe_nonneg q.val,hqT⟩ :=
        extendDysonWindowPath_of_mem hT _ ⟨NNReal.coe_nonneg q.val,hqT⟩
      rw [hEq] at hInit hRad
      exact hw hBefore hInit hForce hRad
    · exact ae_of_all P fun _ hi hj hq hqT hm => False.elim (h ⟨hi,hj,hq,hqT,hm⟩)
  have hAll : ∀ᵐ w ∂P, ∀ q A i M K p m k, Good q A i M K p m k w := by
    exact ae_all_iff.mpr fun q => ae_all_iff.mpr fun A => ae_all_iff.mpr fun i => ae_all_iff.mpr fun M =>
      ae_all_iff.mpr fun K => ae_all_iff.mpr fun p => ae_all_iff.mpr fun m => ae_all_iff.mpr (hLoc q A i M K p m)
  filter_upwards [hBnd,hz,hAll] with w hw hStart hEvery
  by_contra! hFail
  have hFail' (k : ℕ) : τ k w < (T:ℝ) := lt_of_le_of_ne (hUpper k w) (hFail k)
  obtain ⟨hσ,hσT,Z,L,hZC,hEq,hOrd,hZ,hL,hHit⟩ := exists_shortRange_failedCaps_collision
    (show 0 < (T:ℝ) by exact_mod_cast hTpos) J hSym hN γ hγ hLim (z w) hStart
    (W w+dysonWindowIntegrableSignalPrimitive hT (hd w)) (fun k => X k w) (fun k => hX k w)
    (hτ w) (fun h => hCons h w) hFail' (by obtain ⟨R,_,hR⟩ := hw; exact ⟨R,hR⟩)
  let σ := sSup (range (fun k => τ k w))
  have hCover (t : ℝ) (ht : t < σ) : ∃ k, t < τ k w := by
    by_contra! h
    exact ht.not_ge (csSup_le (range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact h k))
  obtain ⟨R,_,hR⟩ := hw
  have hMax (t : ℝ) (ht : t ∈ Ico 0 σ) (i : Fin (n+1)) : |Z t i| ≤ R := by
    obtain ⟨k,hk⟩ := hCover t ht.2
    rw [hEq k ⟨ht.1,hk⟩]
    exact hR k t ⟨ht.1,hk⟩ i
  have hContinuous (q : ℝ) (hq : 0 < q) (hqT : q ≤ T) : ContinuousOn (d w) (Icc q T) := by
    have he : (q.toNNReal:ℝ) = q := Real.coe_toNNReal _ hq.le
    have hNN : 0 < q.toNNReal := NNReal.coe_pos.mp (he.symm ▸ hq)
    have hNT : q.toNNReal ≤ T := NNReal.coe_le_coe.mp (he.symm ▸ hqT)
    simpa only [he] using hc q.toNNReal hNN hNT w
  obtain ⟨A,i,M,K,p,m,q,hi,hj,hq,hqs,hStartB,hForce,hInitial,hm,hZero,hGuard⟩ :=
    exists_shortRange_countable_collision_localization hσ hσT hZ hOrd hHit hMax hContinuous U hU
  obtain ⟨k,hqk⟩ := hCover _ hqs
  have hE := hEvery q A i M K p m k hi hj hq (hqs.le.trans hσT) hm hqk
  have he : Z (q.val:ℝ) = x k w (q.val:ℝ) := hEq k ⟨hq.le,hqk⟩
  rw [he] at hStartB hInitial
  exact hE hStartB hForce hInitial ⟨σ,⟨hqs,hσT⟩,Z,hCover,hEq,hZero,hGuard⟩

end LevyProbe
