module

public import Gaussian.ShortRangeMatrixBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The one-sided induction step for the spatial tail of the Duhamel integrands. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: in the three-factor Duhamel product, a
path must cross the left cut in the first profile, cross the gap between
the cuts in the inserted generator, or reach the right label from the
left part of the preceding product. These are the three contributions
in LSY v4 (4.67)–(4.74). The bounds are only needed on these crossings. -/
theorem abs_shortRangeDuhamelCut_mul_le {U R A : Matrix ι ι ℝ} {u r a : ℝ}
    (hU : MatrixAbsSumBound U u) (hR : MatrixAbsSumBound R r) (hA : MatrixAbsSumBound A a)
    (near left : Finset ι) (i j : ι) {leakage gap tail : ℝ}
    (hLeakage : 0 ≤ leakage) (hGap : 0 ≤ gap) (hTail : 0 ≤ tail)
    (hUFar : ∀ k ∉ near, |U i k| ≤ leakage)
    (hRCross : ∀ k ∈ near, ∀ l ∉ left, |R k l| ≤ gap)
    (hALeft : ∀ l ∈ left, |A l j| ≤ tail) :
    |(U * R * A) i j| ≤ leakage * r * a + u * gap * a + u * r * tail := by
  classical
  have hTerm (k l : ι) : |U i k| * |R k l| * |A l j| ≤
      leakage * (|R k l| * |A l j|) + gap * (|U i k| * |A l j|) + tail * (|U i k| * |R k l|) := by
    have h₁ := mul_nonneg hLeakage (mul_nonneg (abs_nonneg (R k l)) (abs_nonneg (A l j)))
    have h₂ := mul_nonneg hGap (mul_nonneg (abs_nonneg (U i k)) (abs_nonneg (A l j)))
    have h₃ := mul_nonneg hTail (mul_nonneg (abs_nonneg (U i k)) (abs_nonneg (R k l)))
    by_cases hk : k ∈ near
    · by_cases hl : l ∈ left
      · have h := mul_le_mul_of_nonneg_left (hALeft l hl)
          (mul_nonneg (abs_nonneg (U i k)) (abs_nonneg (R k l)))
        nlinarith only [h, h₁, h₂]
      · have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hRCross k hk l hl) (abs_nonneg (U i k))) (abs_nonneg (A l j))
        nlinarith only [h, h₁, h₃]
    · have h := mul_le_mul_of_nonneg_right (hUFar k hk)
        (mul_nonneg (abs_nonneg (R k l)) (abs_nonneg (A l j)))
      nlinarith only [h, h₂, h₃]
  have hExpanded : |(U * R * A) i j| ≤ ∑ k, ∑ l, |U i k| * |R k l| * |A l j| := by
    rw [mul_assoc, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, Matrix.mul_apply]
    have h := Finset.abs_sum_le_sum_abs (fun l => R k l * A l j) Finset.univ
    calc
      _ ≤ |U i k| * (∑ l, |R k l * A l j|) := mul_le_mul_of_nonneg_left h (abs_nonneg (U i k))
      _ = _ := by simp only [Finset.mul_sum, abs_mul, mul_assoc]
  have hFirst : (∑ k, ∑ l, |R k l| * |A l j|) ≤ r * a := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    calc
      _ ≤ ∑ l, r * |A l j| := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (hR.column l) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hA.column j) hR.nonneg
  have hSecond : (∑ k, ∑ l, |U i k| * |A l j|) ≤ u * a := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (hU.row i) (hA.column j) (Finset.sum_nonneg fun _ _ => abs_nonneg _) hU.nonneg
  have hThird : (∑ k, ∑ l, |U i k| * |R k l|) ≤ u * r := by
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ k, |U i k| * r := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hR.row k) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hU.row i) hR.nonneg
  calc
    _ ≤ ∑ k, ∑ l, |U i k| * |R k l| * |A l j| := hExpanded
    _ ≤ ∑ k, ∑ l, (leakage * (|R k l| * |A l j|) + gap * (|U i k| * |A l j|) +
        tail * (|U i k| * |R k l|)) := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hTerm k l
    _ = leakage * (∑ k, ∑ l, |R k l| * |A l j|) + gap * (∑ k, ∑ l, |U i k| * |A l j|) +
        tail * (∑ k, ∑ l, |U i k| * |R k l|) := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ leakage * (r * a) + gap * (u * a) + tail * (u * r) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hFirst hLeakage)
        (mul_le_mul_of_nonneg_left hSecond hGap)) (mul_le_mul_of_nonneg_left hThird hTail)
    _ = _ := by ring

end LevyProbe
