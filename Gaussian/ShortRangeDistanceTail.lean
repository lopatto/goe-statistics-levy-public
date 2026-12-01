module

public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Dist

/-! The inverse-square tail sum over the finite particle index set. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

private theorem sum_Ioc_inv_sq_le_inv {cutoff n : ℕ} (hCutoff : 0 < cutoff) :
    (∑ j ∈ Finset.Ioc cutoff n, ((j : ℝ)^2)⁻¹) ≤ (cutoff : ℝ)⁻¹ := by
  by_cases h : cutoff ≤ n
  · exact (sum_Ioc_inv_sq_le_sub hCutoff.ne' h).trans (sub_le_self _ (by positivity))
  · have hEmpty : Finset.Ioc cutoff n = ∅ := by
      ext j
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hEmpty, Finset.sum_empty]
    positivity

/-- `universalityperturbation2`: summing inverse-square jump weights
beyond an index distance costs at most twice the reciprocal distance,
with the same bound in every row and column (LSY v4 (3.104) and (4.59)). -/
theorem sum_inv_sq_dist_gt_le {n : ℕ} (i : Fin n) {cutoff : ℕ} (hCutoff : 0 < cutoff) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => cutoff < Nat.dist i.val j.val),
      ((Nat.dist i.val j.val : ℝ)^2)⁻¹) ≤ 2 / (cutoff : ℝ) := by
  let Δ (j : Fin n) := Nat.dist i.val j.val
  let s := Finset.univ.filter (fun j : Fin n => cutoff < Δ j)
  let left := s.filter (fun j => j.val ≤ i.val)
  let right := s.filter (fun j => ¬ j.val ≤ i.val)
  have hInjLeft : Set.InjOn Δ left := by
    intro j hj k hk hd
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    change Nat.dist i.val j.val = Nat.dist i.val k.val at hd
    rw [Nat.dist_eq_sub_of_le_right hj', Nat.dist_eq_sub_of_le_right hk'] at hd
    exact Fin.ext (by omega)
  have hInjRight : Set.InjOn Δ right := by
    intro j hj k hk hd
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    change Nat.dist i.val j.val = Nat.dist i.val k.val at hd
    rw [Nat.dist_eq_sub_of_le (le_of_not_ge hj'), Nat.dist_eq_sub_of_le (le_of_not_ge hk')] at hd
    exact Fin.ext (by omega)
  have hSide (A : Finset (Fin n)) (hA : A ⊆ s) (hInj : Set.InjOn Δ A) :
      (∑ j ∈ A, ((Δ j : ℝ)^2)⁻¹) ≤ (cutoff : ℝ)⁻¹ := by
    have hSub : A.image Δ ⊆ Finset.Ioc cutoff n := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      apply Finset.mem_Ioc.mpr
      refine ⟨(Finset.mem_filter.mp (hA hj)).2, ?_⟩
      have hi := i.isLt
      have hj' := j.isLt
      dsimp [Δ, Nat.dist]
      omega
    calc
      _ = ∑ k ∈ A.image Δ, ((k : ℝ)^2)⁻¹ := (Finset.sum_image hInj).symm
      _ ≤ ∑ k ∈ Finset.Ioc cutoff n, ((k : ℝ)^2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun k _ _ => inv_nonneg.mpr (sq_nonneg _))
      _ ≤ _ := sum_Ioc_inv_sq_le_inv hCutoff
  have hLeft := hSide left (Finset.filter_subset _ _) hInjLeft
  have hRight := hSide right (Finset.filter_subset _ _) hInjRight
  change (∑ j ∈ s, ((Δ j : ℝ)^2)⁻¹) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j.val ≤ i.val)]
  calc
    _ ≤ (cutoff : ℝ)⁻¹ + (cutoff : ℝ)⁻¹ := add_le_add hLeft hRight
    _ = _ := by rw [div_eq_mul_inv, two_mul]

end LevyProbe
