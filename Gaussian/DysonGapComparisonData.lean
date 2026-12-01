module

public import Gaussian.DysonCommonSignal
public import Gaussian.DysonCouplingProduct
import Mathlib.Order.Fin.Basic

/-! The common-signal drift preserves the order of adjacent gaps at a contact point. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The adjacent gaps of an ordered vector are indexed by its left ranks. -/
def dysonAdjacentGap {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  x i.succ - x i.castSucc

/-- Recover the array starting at zero with the given adjacent gaps. -/
def dysonIntegrateAdjacentGap {n : ℕ} (g : Fin n → ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ k ∈ Finset.range j.val, if hk : k < n then g ⟨k,hk⟩ else 0

theorem dysonAdjacentGap_integrate {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    dysonAdjacentGap (dysonIntegrateAdjacentGap g) i = g i := by
  simp [dysonAdjacentGap,dysonIntegrateAdjacentGap,Finset.sum_range_succ,i.isLt]

theorem continuous_dysonIntegrateAdjacentGap (n : ℕ) :
    Continuous (dysonIntegrateAdjacentGap (n:=n)) := by
  apply continuous_pi
  intro j
  unfold dysonIntegrateAdjacentGap
  refine continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- The reference initial configuration has the componentwise minimum of the two gap arrays. -/
def dysonLowerGapStart {n : ℕ} (x y : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  dysonIntegrateAdjacentGap fun i => min (dysonAdjacentGap x i) (dysonAdjacentGap y i)

theorem strictMono_dysonLowerGapStart {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) : StrictMono (dysonLowerGapStart x y) := by
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  apply sub_pos.1
  change 0 < dysonAdjacentGap (dysonLowerGapStart x y) i
  rw [dysonLowerGapStart,dysonAdjacentGap_integrate]
  exact lt_min (sub_pos.2 (hx (Fin.castSucc_lt_succ_iff.2 le_rfl)))
    (sub_pos.2 (hy (Fin.castSucc_lt_succ_iff.2 le_rfl)))

theorem continuous_dysonLowerGapStart (n : ℕ) :
    Continuous (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) => dysonLowerGapStart p.1 p.2) := by
  apply (continuous_dysonIntegrateAdjacentGap n).comp
  apply continuous_pi
  intro i
  have h (j : Fin (n+1)) := (continuous_apply (A:=fun _ : Fin (n+1) => ℝ) j)
  exact (((h _).comp continuous_fst).sub ((h _).comp continuous_fst)).min
    (((h _).comp continuous_snd).sub ((h _).comp continuous_snd))

theorem dysonAdjacentGap_lowerGapStart_le_interpolate {n : ℕ} {α : ℝ} (hα : α ∈ Icc 0 1)
    (x y : Fin (n+1) → ℝ) (i : Fin n) :
    dysonAdjacentGap (dysonLowerGapStart x y) i ≤
      dysonAdjacentGap (dysonInterpolateInitial α x y) i := by
  rw [dysonLowerGapStart,dysonAdjacentGap_integrate]
  let d := min (dysonAdjacentGap x i) (dysonAdjacentGap y i)
  have hX : α*d ≤ α * dysonAdjacentGap x i := mul_le_mul_of_nonneg_left (min_le_left _ _) hα.1
  have hY : (1-α)*d ≤ (1-α) * dysonAdjacentGap y i :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.2 hα.2)
  change d ≤ (α*x i.succ+(1-α)*y i.succ) - (α*x i.castSucc+(1-α)*y i.castSucc)
  unfold dysonAdjacentGap at hX hY
  nlinarith only [hX,hY]

/-- The difference generator with same-signal two-array rates. -/
def dysonDifferenceGenerator {n : ℕ} (x y u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k, dysonComparisonRate x y i k * (u k-u i)

/-- At the boundary of the cone of nondecreasing coordinate differences, the adjacent drift
points inward. The coefficient order follows directly from the distances to the two adjacent
ranks for each outside rank. -/
theorem dysonDifferenceGenerator_adjacentGap_nonneg {n : ℕ} {x y u : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hu : Monotone u) (i : Fin n)
    (hEq : u i.succ = u i.castSucc) :
    0 ≤ dysonAdjacentGap (dysonDifferenceGenerator x y u) i := by
  let j := i.succ
  let l := i.castSucc
  have hlj : l < j := Fin.castSucc_lt_succ_iff.2 le_rfl
  change 0 ≤ (∑ k, dysonComparisonRate x y j k*(u k-u j)) -
    ∑ k, dysonComparisonRate x y l k*(u k-u l)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro k _
  change u j = u l at hEq
  rw [hEq,← sub_mul]
  rcases Fin.succ_le_or_le_castSucc k i with hk | hk
  · change j ≤ k at hk
    rcases eq_or_lt_of_le hk with e | h
    · rw [← e,hEq,sub_self,mul_zero]
    · have hJx : 0 < x k-x j := sub_pos.2 (hx h)
      have hJy : 0 < y k-y j := sub_pos.2 (hy h)
      have hx' : x k-x j ≤ x k-x l := sub_le_sub_left (hx hlj).le _
      have hy' : y k-y j ≤ y k-y l := sub_le_sub_left (hy hlj).le _
      have hP : (x k-x j)*(y k-y j) ≤ (x k-x l)*(y k-y l) :=
        mul_le_mul hx' hy' hJy.le (hJx.le.trans hx')
      have hRate : dysonComparisonRate x y l k ≤ dysonComparisonRate x y j k := by
        rw [dysonComparisonRate_comm x y l k,dysonComparisonRate_comm x y j k,dysonComparisonRate,
          dysonComparisonRate]
        refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ ?_ (mul_pos hJx hJy)).2 hP) (by positivity)
        exact (mul_pos hJx hJy).trans_le hP
      exact mul_nonneg (sub_nonneg.2 hRate) (sub_nonneg.2 (hu (hlj.le.trans hk)))
  · change k ≤ l at hk
    rcases eq_or_lt_of_le hk with e | h
    · rw [e,sub_self,mul_zero]
    · have hLx : 0 < x l-x k := sub_pos.2 (hx h)
      have hLy : 0 < y l-y k := sub_pos.2 (hy h)
      have hx' : x l-x k ≤ x j-x k := sub_le_sub_right (hx hlj).le _
      have hy' : y l-y k ≤ y j-y k := sub_le_sub_right (hy hlj).le _
      have hP : (x l-x k)*(y l-y k) ≤ (x j-x k)*(y j-y k) :=
        mul_le_mul hx' hy' hLy.le (hLx.le.trans hx')
      have hRate : dysonComparisonRate x y j k ≤ dysonComparisonRate x y l k := by
        unfold dysonComparisonRate
        refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ ?_ (mul_pos hLx hLy)).2 hP) (by positivity)
        exact (mul_pos hLx hLy).trans_le hP
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hRate) (sub_nonpos.2 (hu hk))

end LevyProbe
