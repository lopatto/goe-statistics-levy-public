module

public import Gaussian.DysonWindowTranslatedExit
public import Gaussian.DysonClusterLeftLimitCrossings
public import Gaussian.DysonClusterCappedGuard

/-! A finite collision produces every lower-radius crossing on a deterministic restart. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The cap-consistent cluster approach to radius zero transfers to the translated cap family
for every lower cutoff. The restarted upper endpoint retains the original terminal sentinel. -/
theorem exists_shortRange_restartCluster_crossing_of_leftLimit {n : ℕ} {q T σ : ℝ}
    (hq : 0 ≤ q) (hqσ : q < σ) (hσT : σ ≤ T) (A : Finset (Fin (n+1)))
    (γ : ℕ → ℝ) (k₀ : ℕ) (Z : ℝ → Fin (n+1) → ℝ)
    (X : ℕ → DysonWindowPath (n+1) T) (Y : ℕ → DysonWindowPath (n+1) (T-q))
    {ξ K U : ℝ} :
    let hT := hq.trans (hqσ.le.trans hσT)
    let hU := sub_nonneg.mpr (hqσ.le.trans hσT)
    let r (x : Fin (n+1) → ℝ) := dysonClusterRadiusSq (fun i : A => x i.val)
    let τ (k : ℕ) := dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (X k)
    let τ' (k : ℕ) := dysonWindowFirstHit hU (dysonAdjacentGapBadSet n (γ k)) (Y k)
    (∀ u < σ, ∃ k ≥ k₀, u < τ k) →
    (∀ k, EqOn Z (extendDysonWindowPath hT (X k)) (Ico 0 (τ k))) →
    (∀ k ≥ k₀, q ≤ τ k ∧ translateDysonWindowPath hq (hqσ.le.trans hσT) (X k) = Y k) →
    Tendsto (r ∘ Z) (𝓝[<] σ) (𝓝 0) →
    (∀ s ∈ Ico q σ, Z s ∈ dysonClusterCappedConfig A 0 ξ K U) →
    ∀ ℓ > 0, ∃ k, ∃ u ∈ Icc (0:ℝ) (T-q), r (extendDysonWindowPath hU (Y k) u) < ℓ ∧
      ∀ v ∈ Icc (0:ℝ) u, v ≤ τ' k ∧ extendDysonWindowPath hU (Y k) v ∈ dysonClusterCappedConfig A 0 ξ K U := by
  intro hT hU r τ τ' hCover hAgree hRestart hZero hGood ℓ hℓ
  have hLow : ∀ᶠ u in 𝓝[<] σ, r (Z u) < ℓ := (tendsto_order.mp hZero).2 ℓ hℓ
  have hInside : ∀ᶠ u in 𝓝[<] σ, u ∈ Ioo q σ := Ioo_mem_nhdsLT hqσ
  obtain ⟨u,hu,hBelow⟩ := (hInside.and hLow).exists
  obtain ⟨k,hk,huK⟩ := hCover u hu.2
  let hqT := hqσ.le.trans hσT
  have hτ' : τ' k = τ k-q := by
    change dysonWindowFirstHit hU (dysonAdjacentGapBadSet n (γ k)) (Y k) = _
    rw [← (hRestart k hk).2]
    exact dysonWindowFirstHit_translate hq hqT (isClosed_dysonAdjacentGapBadSet n _) (X k) (hRestart k hk).1
  have hEval (v : ℝ) (hv : v ∈ Icc (0:ℝ) (u-q)) : extendDysonWindowPath hU (Y k) v = Z (v+q) := by
    have hvT : v ∈ Icc (0:ℝ) (T-q) := ⟨hv.1,hv.2.trans (sub_le_sub_right (hu.2.le.trans hσT) _)⟩
    rw [← (hRestart k hk).2, extend_translateDysonWindowPath_of_mem hq hqT (X k) hvT]
    exact (hAgree k ⟨add_nonneg hv.1 hq,(le_sub_iff_add_le.mp hv.2).trans_lt huK⟩).symm
  have hU' : u-q ∈ Icc (0:ℝ) (T-q) := ⟨sub_nonneg.mpr hu.1.le,sub_le_sub_right (hu.2.le.trans hσT) _⟩
  refine ⟨k,u-q,hU',?_,?_⟩
  · rw [hEval _ ⟨hU'.1,le_rfl⟩,sub_add_cancel]
    exact hBelow
  · intro v hv
    refine ⟨?_,?_⟩
    · rw [hτ']
      exact hv.2.trans (sub_le_sub_right huK.le q)
    · rw [hEval v hv]
      exact hGood _ ⟨le_add_of_nonneg_left hv.1,(le_sub_iff_add_le.mp hv.2).trans_lt hu.2⟩

end LevyProbe
