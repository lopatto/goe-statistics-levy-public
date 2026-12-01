module

public import Gaussian.DysonClusterRadialDrift
import Mathlib.Tactic.Linarith

/-! One adjacent unit interaction gives the critical dimension for a colliding block. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- In the original normalization, the radial dimension is the number of
centered noise coordinates plus half the ordered internal edge mass. -/
theorem two_le_dysonCluster_dimension_of_unit_pair {ι : Type*} [Fintype ι]
    (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j) (hSym : ∀ i j, c j i = c i j)
    {i j : ι} (hij : i ≠ j) (hEdge : 1 ≤ c i j) :
    2 ≤ (Fintype.card ι:ℝ)-1+(∑ a, ∑ b, c a b)/2 := by
  classical
  let r (a : ι) := ∑ b, c a b
  have hRow (a : ι) : 0 ≤ r a := Finset.sum_nonneg fun b _ => hc a b
  have hi : 1 ≤ r i := hEdge.trans (Finset.single_le_sum (fun b _ => hc i b) (Finset.mem_univ j))
  have hj : 1 ≤ r j := by
    apply LE.le.trans _ (Finset.single_le_sum (fun b _ => hc j b) (Finset.mem_univ i))
    rw [hSym i j]
    exact hEdge
  have hSum : 2 ≤ ∑ a, r a := by
    calc
      _ ≤ r i+r j := by linarith only [hi,hj]
      _ = ∑ a ∈ ({i,j}:Finset ι), r a := by simp [hij]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hRow a
  have hCard : 2 ≤ Fintype.card ι := by
    calc
      _ = ({i,j}:Finset ι).card := by simp [hij]
      _ ≤ _ := Finset.card_le_univ _
  have hCard' : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hCard
  linarith only [hCard',hSum]

end LevyProbe
