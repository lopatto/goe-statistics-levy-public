module

public import Gaussian.DysonSolutionPathSpace

/-! Observing a fixed subset of ranks and times contracts the compact path norm. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The exact observation on any fixed compact run of times and finite rank set. -/
def shortRangeRankTimeProjection {n : ℕ} {T : ℝ} {K ι : Type*}
    [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n) :
    DysonWindowPath n T →L[ℝ] C(K,ι → ℝ) := by
  let L : DysonWindowPath n T →ₗ[ℝ] C(K,ι → ℝ) :=
    { toFun := fun X => ⟨fun t i => X (τ t) (rank i),continuous_pi fun i =>
        (continuous_apply (rank i)).comp (X.continuous.comp τ.continuous)⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  refine L.mkContinuous 1 fun X => ?_
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  exact (norm_le_pi_norm (X (τ t)) (rank i)).trans (ContinuousMap.norm_coe_le_norm X (τ t))

theorem shortRangeRankTimeProjection_apply {n : ℕ} {T : ℝ} {K ι : Type*}
    [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n) (X : DysonWindowPath n T) (t : K) (i : ι) :
    shortRangeRankTimeProjection τ rank X t i = X (τ t) (rank i) := rfl

theorem norm_shortRangeRankTimeProjection_apply_le {n : ℕ} {T : ℝ} {K ι : Type*}
    [TopologicalSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n) (X : DysonWindowPath n T) :
    ‖shortRangeRankTimeProjection τ rank X‖ ≤ ‖X‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [shortRangeRankTimeProjection_apply]
  exact (norm_le_pi_norm (X (τ t)) (rank i)).trans (ContinuousMap.norm_coe_le_norm X (τ t))

end LevyProbe
