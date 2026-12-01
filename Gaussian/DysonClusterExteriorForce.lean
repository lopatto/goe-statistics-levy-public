module

public import Gaussian.DysonCollisionClusters
public import Gaussian.DysonClusterRepulsion
public import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Ring

/-! A separated exterior contributes bounded drift to the colliding cluster. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The exterior reciprocal sum is bounded by the number of labels divided by
the separation. The nonsingular source force adds its original bound. -/
theorem abs_dysonCluster_exteriorForce_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Finset κ) (C : κ → κ → ℝ) (x H : κ → ℝ)
    (hC : ∀ i j, C i j ∈ Set.Icc 0 1) {N δ M : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) (hH : ∀ i ∈ A, |H i| ≤ M)
    (hGap : ∀ i ∈ A, ∀ j ∉ A, δ ≤ |x i-x j|) (i : κ) (hi : i ∈ A) :
    |N⁻¹*(∑ j ∈ Finset.univ \ A, C i j/(x i-x j))+H i| ≤
      N⁻¹*((Fintype.card κ:ℝ)*δ⁻¹)+M := by
  classical
  have hExt (j : κ) (hj : j ∈ Finset.univ \ A) : |C i j/(x i-x j)| ≤ δ⁻¹ := by
    have hj' := (Finset.mem_sdiff.mp hj).2
    have hSep := hGap i hi j hj'
    rw [abs_div,abs_of_nonneg (hC i j).1]
    calc
      _ ≤ 1/|x i-x j| := div_le_div_of_nonneg_right (hC i j).2 (abs_nonneg _)
      _ ≤ 1/δ := one_div_le_one_div_of_le hδ hSep
      _ = δ⁻¹ := one_div δ
  have hS : |∑ j ∈ Finset.univ \ A, C i j/(x i-x j)| ≤ (Fintype.card κ:ℝ)*δ⁻¹ := by
    calc
      _ ≤ ∑ j ∈ Finset.univ \ A, |C i j/(x i-x j)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ Finset.univ \ A, δ⁻¹ := Finset.sum_le_sum hExt
      _ = (((Finset.univ \ A).card:ℕ):ℝ)*δ⁻¹ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (inv_nonneg.mpr hδ.le)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hN.le)]
  exact add_le_add (mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hN.le)) (hH i hi)

end LevyProbe
