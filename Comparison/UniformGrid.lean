module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A closed interval has a uniform net with a prescribed number of subintervals. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The uniform grid includes both endpoints, even when they coincide. -/
def intervalGridPoint (a b : ℝ) (M : ℕ) (j : Fin (M+1)) : ℝ := a + (b - a) / M * (j : ℕ)

theorem intervalGridPoint_mem_Icc {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    (j : Fin (M+1)) : intervalGridPoint a b M j ∈ Icc a b := by
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.mp j.isLt
  have hj' : ((j : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hj
  have hgap : 0 ≤ (b-a)/M := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  unfold intervalGridPoint
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hle := mul_le_mul_of_nonneg_left hj' hgap
    rw [div_mul_cancel₀ _ hM'.ne'] at hle
    linarith

/-- `pdeltaetaincrease`, `bddeltaprobabilityestimate`: every point of an interval
is within one mesh spacing of a grid point of that interval. -/
theorem exists_intervalGridPoint_dist_le {a b x : ℝ} (hx : x ∈ Icc a b) {M : ℕ} (hM : 0 < M) :
    ∃ j : Fin (M+1), |x - intervalGridPoint a b M j| ≤ (b-a)/M := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hab
  · subst b
    have hxa : x = a := le_antisymm hx.2 hx.1
    subst x
    exact ⟨0, by simp [intervalGridPoint]⟩
  · have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    have hgap : 0 < b - a := sub_pos.mpr hab
    let y := (x-a)/(b-a) * M
    have hy₀ : 0 ≤ y := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hgap.le) (by positivity)
    have hyM : y ≤ (M : ℝ) := by
      have hy := (div_le_iff₀ hgap).2 (show x-a ≤ 1*(b-a) by linarith [hx.2])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hy hM'.le
    let j : Fin (M+1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hyM)⟩
    have hjy : ((j : ℕ) : ℝ) ≤ y := Nat.floor_le hy₀
    have hyj : y < ((j : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
    have heqx : x = a + (b-a)/M * y := by
      dsimp [y]
      field_simp
      ring
    have heqd : x - intervalGridPoint a b M j = (b-a)/M * (y - (j : ℕ)) := by
      conv_lhs => rw [heqx]
      unfold intervalGridPoint
      ring
    refine ⟨j, ?_⟩
    rw [heqd, abs_of_nonneg (mul_nonneg (div_nonneg hgap.le hM'.le) (sub_nonneg.mpr hjy))]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show y - ((j : ℕ) : ℝ) ≤ 1 by linarith) (div_nonneg hgap.le hM'.le)

/-- The interval net can be chosen on the left, so it is the start of
a forward time cell. -/
theorem exists_lower_intervalGridPoint {a b x : ℝ} (hx : x ∈ Icc a b)
    {M : ℕ} (hM : 0 < M) :
    ∃ j : Fin (M+1), intervalGridPoint a b M j ≤ x ∧
      x-intervalGridPoint a b M j ≤ (b-a)/M := by
  obtain ⟨j,hj⟩ := exists_intervalGridPoint_dist_le hx hM
  by_cases h : intervalGridPoint a b M j ≤ x
  · exact ⟨j,h,(abs_le.mp hj).2⟩
  · have hj₀ : (j : ℕ) ≠ 0 := by
      intro hzero
      have he : intervalGridPoint a b M j = a := by simp [intervalGridPoint,hzero]
      exact h (he.symm ▸ hx.1)
    let k : Fin (M+1) := ⟨(j : ℕ)-1, (Nat.sub_le _ _).trans_lt j.isLt⟩
    have hVal : (j : ℕ) = (k : ℕ)+1 := by change _ = (j : ℕ)-1+1; omega
    have he : intervalGridPoint a b M j = intervalGridPoint a b M k+(b-a)/M := by
      unfold intervalGridPoint
      rw [hVal,Nat.cast_add,Nat.cast_one]
      ring
    have hd := abs_le.mp hj
    refine ⟨k,?_,?_⟩
    · linarith only [hd.1,he]
    · linarith only [he,lt_of_not_ge h]

end LevyProbe
