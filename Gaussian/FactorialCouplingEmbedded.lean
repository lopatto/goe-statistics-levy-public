module

public import Gaussian.FactorialCoupling
public import Gaussian.DysonRankPadding

/-! Ordered factorial tests for a retained rank block in a larger spectrum. -/

@[expose] public section

noncomputable section

open Function Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- If every added label is outside the test support, the enlarged factorial
sum is exactly the factorial sum evaluated through the retained embedding. -/
theorem sum_orderedFactorialSum_eq_of_outside_embedding
    {n m k : ℕ} {A : Type*} [AddCommMonoid A] (j : Fin n ↪ Fin m)
    (y : Fin m → ℝ) {F : (Fin k → ℝ) → A} {R : ℝ}
    (hSupport : ∀ v i, R < |v i| → F v = 0)
    (hOutside : ∀ i ∉ Set.range j, R < |y i|) :
    (∑ ρ : Fin k ↪ Fin m, F (fun i => y (ρ i))) =
      ∑ ρ : Fin k ↪ Fin n, F (fun i => y (j (ρ i))) := by
  classical
  let f : (Fin k ↪ Fin n) ↪ (Fin k ↪ Fin m) :=
    ⟨fun ρ => ρ.trans j,fun a b hab => Function.Embedding.ext fun i =>
      j.injective (congrArg (fun ρ : Fin k ↪ Fin m => ρ i) hab)⟩
  let J := (Finset.univ : Finset (Fin k ↪ Fin n)).map f
  have hZero (ρ : Fin k ↪ Fin m) (_hρ : ρ ∈ Finset.univ) (hNot : ρ ∉ J) :
      F (fun i => y (ρ i)) = 0 := by
    by_contra hNZ
    have hRetained (i : Fin k) : ρ i ∈ Set.range j := by
      by_contra hi
      exact hNZ (hSupport _ i (hOutside _ hi))
    choose q hq using hRetained
    let ι : Fin k ↪ Fin n := ⟨q,fun a b hab =>
      ρ.injective ((hq a).symm.trans ((congrArg j hab).trans (hq b)))⟩
    have hEq : f ι = ρ := Function.Embedding.ext hq
    exact hNot (Finset.mem_map.mpr ⟨ι,Finset.mem_univ _,hEq⟩)
  rw [← Finset.sum_subset (Finset.subset_univ J) hZero]
  exact Finset.sum_map _ _ _

/-- An ordered consecutive retained block places all ghosts outside a
compact support once the two retained boundary observations bracket it. -/
theorem outside_dysonPaddedRank_of_boundary
    {n : ℕ} (center lo hi : Fin (n+1)) {y : Fin (2*n+1) → ℝ} (hy : Monotone y) {R : ℝ}
    (hL : y (dysonPaddedRank center lo) < -R) (hU : R < y (dysonPaddedRank center hi)) :
    ∀ i ∉ Set.range (dysonPaddedRank center), R < |y i| := by
  intro i hOutside
  have hInterval : ¬(n-center.val ≤ i.val ∧ i.val < n-center.val+(n+1)) :=
    fun h => hOutside ((mem_range_dysonPaddedRank_iff center i).2 h)
  by_cases hLeft : i.val < n-center.val
  · have h : i ≤ dysonPaddedRank center lo := by
      change i.val ≤ (dysonPaddedRank center lo).val
      rw [dysonPaddedRank_val]
      omega
    exact (show R < -y i by linarith only [hL,hy h]).trans_le (neg_le_abs _)
  · have hRight : n-center.val+(n+1) ≤ i.val := by omega
    have h : dysonPaddedRank center hi ≤ i := by
      change (dysonPaddedRank center hi).val ≤ i.val
      rw [dysonPaddedRank_val]
      have hh := hi.isLt
      omega
    exact (hU.trans_le (hy h)).trans_le (le_abs_self _)

/-- A localized coupling through an embedding retains the original active
tuple count even though the second spectrum has additional particles. -/
theorem norm_orderedFactorialSum_sub_le_of_embedded_local_coupling
    {n m k : ℕ} {E : Type*} [NormedAddCommGroup E] (j : Fin n ↪ Fin m)
    {F : (Fin k → ℝ) → E} {K : ℝ≥0} (hLip : LipschitzWith K F) {R e : ℝ} (he : 0 ≤ e)
    (hSupport : ∀ v i, R < |v i| → F v = 0) (sites : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hExtraneous : ∀ i ∉ Set.range j, R < |y i|)
    (hOutside : ∀ i ∉ sites, R < |x i| ∧ R < |y (j i)|)
    (hClose : ∀ i ∈ sites, |x i-y (j i)| ≤ e) :
    ‖(∑ ρ : Fin k ↪ Fin n, F (fun i => x (ρ i)))-
      (∑ ρ : Fin k ↪ Fin m, F (fun i => y (ρ i)))‖ ≤ (sites.card : ℝ)^k*((K : ℝ)*e) := by
  rw [sum_orderedFactorialSum_eq_of_outside_embedding j y hSupport hExtraneous]
  exact norm_orderedFactorialSum_sub_le_of_local_coupling
    hLip he hSupport sites x (y ∘ j) hOutside hClose

end LevyProbe
