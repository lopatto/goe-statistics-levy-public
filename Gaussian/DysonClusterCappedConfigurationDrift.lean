module

public import Gaussian.DysonClusterCappedGuard
public import Gaussian.DysonClusterCappedDrift

/-! Split the exact capped drift on the cluster's closed safe configuration. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- On the safe configuration, the exterior term is bounded independently of the inner gap cap. -/
theorem shortRangeCappedCluster_forceData {n : ℕ} (A : Finset (Fin (n+1)))
    (J : Fin (n+1) → Finset (Fin (n+1))) (hNo : ∀ i, i ∉ J i)
    {N γ ξ K U M : ℝ} (hN : 0 < N) (hγ : 0 < γ) (hξ : 0 < ξ) (hK : 0 ≤ K)
    (x F : Fin (n+1) → ℝ) (hx : x ∈ dysonClusterCappedConfig A γ ξ K U)
    (hF : ∀ i, |F i| ≤ M) :
    let C (i j : Fin (n+1)) : ℝ := if j ∈ J i then 1 else 0
    let xA (i : A) := x i.val
    let H (i : A) := N⁻¹*(∑ j ∈ Finset.univ \ A, C i.val j/(x i.val-x j))+F i.val
    let r (i : A) := shortRangeCappedRepulsion J N γ x i.val+F i.val
    ‖xA‖ ≤ K ∧ dysonClusterRadiusSq xA ≤ U ∧
      (∀ i j : A, C i.val j.val ≠ 0 → xA i ≠ xA j) ∧
      (∀ i : A, |H i| ≤ N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*ξ⁻¹)+M) ∧
      (∀ i : A, r i = N⁻¹*(∑ j : A, C i.val j.val/(xA i-xA j))+H i) := by
  intro C xA H r
  obtain ⟨hMin,hExt,hNorm,hRad⟩ := hx
  have hc (i j : Fin (n+1)) : C i j ∈ Icc 0 1 := by
    by_cases hj : j ∈ J i <;> simp [C,hj]
  have hGap (i j : Fin (n+1)) (hij : C i j ≠ 0) : γ ≤ |x i-x j| := by
    apply dysonAdjacentGap_le_abs_pair hγ hMin
    intro he
    subst j
    exact hij (ite_eq_right (hNo i))
  have hOutside (i : Fin (n+1)) (hi : i ∈ A) (j : Fin (n+1)) (hj : j ∉ A) : ξ ≤ |x i-x j| :=
    hExt ⟨i,hi⟩ ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,hj⟩⟩
  have hNormA : ‖xA‖ ≤ K := (pi_norm_le_iff_of_nonneg (x:=xA) hK).2
    (fun i : A => (norm_le_pi_norm x i.val).trans hNorm)
  refine ⟨hNormA,hRad,?_,?_,?_⟩
  · intro i j hij he
    have hh := hGap i.val j.val hij
    change x i.val = x j.val at he
    rw [he,sub_self,abs_zero] at hh
    exact hγ.not_ge hh
  · intro i
    exact abs_dysonCluster_exteriorForce_le A C x F hc hN hξ (fun j _ => hF j) hOutside i.val i.property
  · intro i
    have hMask := shortRangeCappedRepulsion_apply_eq_sum_mask J N γ x i.val
    have hSplit := shortRangeCappedDrift_eq_cluster_split A C x F (N:=N) hγ hGap i
    exact (congrArg (fun z : ℝ => z + F i.val) hMask).trans hSplit

end LevyProbe
