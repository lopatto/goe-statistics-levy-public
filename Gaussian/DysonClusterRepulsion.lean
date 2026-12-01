module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact radial drift of a cluster of particles with symmetric Dyson interactions. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The reciprocal forces restricted to a cluster contribute one per unordered active
edge to the radial drift, independently of the choice of center. For unit interactions
this is the edge term in the squared Bessel dimension of the cluster. -/
theorem sum_mul_clusterRepulsion_eq_half_edges {ι : Type*} [Fintype ι]
    (c : ι → ι → ℝ) (x : ι → ℝ) (b : ℝ) (hSym : ∀ i j, c j i = c i j)
    (hGap : ∀ i j, c i j ≠ 0 → x i ≠ x j) :
    (∑ i, (x i-b) * ∑ j, c i j/(x i-x j)) = (∑ i, ∑ j, c i j)/2 := by
  let T (i j : ι) := (x i-b) * (c i j/(x i-x j))
  have hPair (i j : ι) : T i j + T j i = c i j := by
    dsimp [T]
    rw [hSym i j]
    by_cases hZero : c i j = 0
    · simp [hZero]
    have hD : x i-x j ≠ 0 := sub_ne_zero.mpr (hGap i j hZero)
    have hDrev : x j-x i = -(x i-x j) := by ring
    rw [hDrev,div_neg]
    field_simp [hD]
    ring
  have hSwap : (∑ i, ∑ j, T j i) = ∑ i, ∑ j, T i j := Finset.sum_comm
  have hDouble : (∑ i, ∑ j, T i j) + (∑ i, ∑ j, T i j) = ∑ i, ∑ j, c i j := by
    calc
      _ = (∑ i, ∑ j, T i j) + (∑ i, ∑ j, T j i) := congrArg (fun u => _ + u) hSwap.symm
      _ = _ := by simp only [← Finset.sum_add_distrib,hPair]
  calc
    _ = ∑ i, ∑ j, T i j := by simp only [Finset.mul_sum,T]
    _ = ((∑ i, ∑ j, T i j) + (∑ i, ∑ j, T i j))/2 := by ring
    _ = _ := by rw [hDouble]

/-- Subtracting the common sample average removes one independent radial noise direction. -/
theorem sum_sq_sub_clusterAverage {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    let n : ℝ := Fintype.card ι
    let b : ℝ := (∑ i, x i)/n
    (∑ i, (x i-b)^2) = (∑ i, (x i)^2) - n*b^2 := by
  intro n b
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hSum : (∑ i, x i) = n*b := by
    dsimp [b]
    field_simp [hn.ne']
  have hTerm (i : ι) : (x i-b)^2 = (x i)^2 - (2*b)*x i + b^2 := by ring
  simp only [hTerm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hSum]
  change (∑ i, (x i)^2) - (2*b)*(n*b) + n*b^2 = _
  ring

end LevyProbe
