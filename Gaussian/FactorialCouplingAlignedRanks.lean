module

public import Gaussian.FactorialCouplingEmbedded

/-! Two different retained rank placements give the same localized factorial comparison. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The two arrays may use different embeddings into a common rank frame.
Only the shared active ranks enter the microscopic coupling estimate. -/
theorem norm_orderedFactorialSum_sub_le_of_aligned_local_coupling
    {n m l k : ℕ} {E : Type*} [NormedAddCommGroup E]
    (ix : Fin n ↪ Fin l) (iy : Fin m ↪ Fin l)
    {F : (Fin k → ℝ) → E} {K : ℝ≥0} (hLip : LipschitzWith K F)
    {R e : ℝ} (he : 0 ≤ e) (hSupport : ∀ v i, R < |v i| → F v = 0)
    (sites : Finset (Fin l)) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hOutsideX : ∀ i, ix i ∉ sites → R < |x i|)
    (hOutsideY : ∀ i, iy i ∉ sites → R < |y i|)
    (hClose : ∀ j ∈ sites, ∃ a b, ix a = j ∧ iy b = j ∧ |x a-y b| ≤ e) :
    ‖(∑ u : Fin k ↪ Fin n, F (fun i => x (u i)))-
      (∑ u : Fin k ↪ Fin m, F (fun i => y (u i)))‖ ≤ (sites.card : ℝ)^k*((K : ℝ)*e) := by
  let padded {r : ℕ} (ι : Fin r ↪ Fin l) (z : Fin r → ℝ) :=
    Function.extend ι z (fun _ => R+1)
  have hRetained {r : ℕ} (ι : Fin r ↪ Fin l) (z : Fin r → ℝ) (i : Fin r) :
      padded ι z (ι i) = z i := ι.injective.extend_apply _ _ _
  have hExtra {r : ℕ} (ι : Fin r ↪ Fin l) (z : Fin r → ℝ) (j : Fin l)
      (hj : j ∉ Set.range ι) : R < |padded ι z j| := by
    unfold padded
    rw [Function.extend_apply' _ _ _ hj]
    exact (lt_add_one R).trans_le (le_abs_self _)
  have hOutside {r : ℕ} (ι : Fin r ↪ Fin l) (z : Fin r → ℝ)
      (hZ : ∀ i, ι i ∉ sites → R < |z i|) (j : Fin l) (hj : j ∉ sites) :
      R < |padded ι z j| := by
    by_cases h : j ∈ Set.range ι
    · obtain ⟨i,rfl⟩ := h
      rw [hRetained ι z]
      exact hZ i hj
    · exact hExtra ι z j h
  have hSum {r : ℕ} (ι : Fin r ↪ Fin l) (z : Fin r → ℝ) :
      (∑ u : Fin k ↪ Fin l, F (fun i => padded ι z (u i))) =
        ∑ u : Fin k ↪ Fin r, F (fun i => z (u i)) := by
    rw [sum_orderedFactorialSum_eq_of_outside_embedding ι (padded ι z) hSupport (hExtra ι z)]
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    funext i
    exact hRetained ι z (u i)
  rw [← hSum ix x,← hSum iy y]
  apply norm_orderedFactorialSum_sub_le_of_local_coupling hLip he hSupport sites (padded ix x) (padded iy y)
  · exact fun j hj => ⟨hOutside ix x hOutsideX j hj,hOutside iy y hOutsideY j hj⟩
  · intro j hj
    obtain ⟨a,b,ha,hb,h⟩ := hClose j hj
    rw [← ha,hRetained ix x]
    rw [ha,← hb,hRetained iy y]
    exact h

end LevyProbe
