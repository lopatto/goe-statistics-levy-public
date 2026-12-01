module

public import Gaussian.DysonClusterRepulsion
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Internal reciprocals cancel and exterior reciprocals have one sign on an ordered prefix. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- For increasing positions, the sum of the repulsion over initial labels
is nonpositive. All interactions within the initial labels cancel exactly. -/
theorem sum_shortRange_reciprocal_prefix_nonpos {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : ι → ι → ℝ) (hc : ∀ i j, 0 ≤ c i j) (hSym : ∀ i j, c j i = c i j)
    (x : ι → ℝ) (hx : Monotone x) (S : Finset ι)
    (hPrefix : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S) :
    (∑ i ∈ S, ∑ j, c i j/(x i-x j)) ≤ 0 := by
  classical
  let b (i j : ι) := c i j/(x i-x j)
  have hb (i j : ι) : b j i = -b i j := by
    unfold b
    rw [hSym, ← neg_sub (x i) (x j), div_neg]
  have hSwap : (∑ i ∈ S, ∑ j ∈ S, b i j) = -(∑ i ∈ S, ∑ j ∈ S, b i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hb i j
  have hZero : (∑ i ∈ S, ∑ j ∈ S, b i j) = 0 := by linarith only [hSwap]
  have hOutside (i j : ι) (hi : i ∈ S) (hj : j ∉ S) : b i j ≤ 0 := by
    have hj' : i ≤ j := (lt_of_not_ge fun h : j ≤ i => hj (hPrefix i hi j h)).le
    exact div_nonpos_of_nonneg_of_nonpos (hc i j) (sub_nonpos.mpr (hx hj'))
  have hSplit (i : ι) : (∑ j, b i j) = (∑ j ∈ S, b i j)+(∑ j ∈ Finset.univ \ S, b i j) := by
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ S)).symm
  change (∑ i ∈ S, ∑ j, b i j) ≤ 0
  simp_rw [hSplit]
  rw [Finset.sum_add_distrib,hZero,zero_add]
  exact Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => hOutside i j hi
    (Finset.mem_sdiff.mp hj).2

end LevyProbe
