module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Dyadic squares around the boundary of the two opposite half-lines. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The square in the opposite-sign quadrant with its vertex at the origin. -/
def oppositeSquare (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) 0 ×ˢ Icc 0 r

private theorem measurableSet_oppositeSquare (r : ℝ) : MeasurableSet (oppositeSquare r) :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem volume_oppositeSquare {r : ℝ} (hr : 0 ≤ r) :
    ((volume : Measure ℝ).prod volume) (oppositeSquare r) = ENNReal.ofReal (r ^ 2) := by
  rw [oppositeSquare, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, zero_sub, neg_neg,
    sub_zero, pow_two, ENNReal.ofReal_mul hr]

private theorem integrable_oppositeSquare_const {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    Integrable ((oppositeSquare r).indicator fun _ => c) ((volume : Measure ℝ).prod volume) := by
  rw [integrable_indicator_iff (measurableSet_oppositeSquare r)]
  have : IsFiniteMeasure (((volume : Measure ℝ).prod volume).restrict (oppositeSquare r)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_oppositeSquare hr]; exact ENNReal.ofReal_lt_top⟩
  exact integrable_const c

private theorem integral_oppositeSquare_const {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    (∫ z : ℝ × ℝ, (oppositeSquare r).indicator (fun _ => c) z ∂((volume : Measure ℝ).prod volume)) =
      r ^ 2 * c := by
  rw [integral_indicator_const _ (measurableSet_oppositeSquare r), Measure.real,
    volume_oppositeSquare hr, ENNReal.toReal_ofReal (sq_nonneg r), smul_eq_mul]

/-- A dyadic majorant with one innermost square and an outer square for each scale. -/
def oppositeSquareEnvelope (B q : ℝ) (L : ℕ) (z : ℝ × ℝ) : ℝ :=
  (oppositeSquare q).indicator (fun _ => B / q ^ 2) z +
    ∑ j ∈ Finset.range L,
      (oppositeSquare ((2 : ℝ) ^ (j + 1) * q)).indicator (fun _ => B / ((2 : ℝ) ^ j * q) ^ 2) z

theorem oppositeSquareEnvelope_nonneg {B : ℝ} (hB : 0 ≤ B) (q : ℝ) (L : ℕ) (z : ℝ × ℝ) :
    0 ≤ oppositeSquareEnvelope B q L z := by
  exact add_nonneg (indicator_nonneg (fun _ _ => div_nonneg hB (sq_nonneg _)) z)
    (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => div_nonneg hB (sq_nonneg _)) z)

theorem integrable_oppositeSquareEnvelope (B : ℝ) {q : ℝ} (hq : 0 < q) (L : ℕ) :
    Integrable (oppositeSquareEnvelope B q L) ((volume : Measure ℝ).prod volume) := by
  unfold oppositeSquareEnvelope
  exact (integrable_oppositeSquare_const hq.le _).add
    (integrable_finsetSum _ fun j _ => integrable_oppositeSquare_const (by positivity) _)

theorem integral_oppositeSquareEnvelope (B : ℝ) {q : ℝ} (hq : 0 < q) (L : ℕ) :
    (∫ z : ℝ × ℝ, oppositeSquareEnvelope B q L z ∂((volume : Measure ℝ).prod volume)) =
      B * (1 + 4 * (L : ℝ)) := by
  unfold oppositeSquareEnvelope
  rw [integral_add (integrable_oppositeSquare_const hq.le _)
      (integrable_finsetSum _ fun j _ => integrable_oppositeSquare_const (by positivity) _),
    integral_oppositeSquare_const hq.le, integral_finsetSum _
      (fun j _ => integrable_oppositeSquare_const (by positivity) _)]
  have hInner : q ^ 2 * (B / q ^ 2) = B := by field_simp [hq.ne']
  rw [hInner]
  calc
    _ = B + ∑ _j ∈ Finset.range L, 4 * B := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_oppositeSquare_const (show 0 ≤ (2 : ℝ) ^ (j + 1) * q by positivity), pow_succ]
      have hTwo : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [hq.ne', hTwo]
      ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem exists_dyadic_bracket {q a : ℝ} (ha : q < a) (L : ℕ)
    (hL : a ≤ (2 : ℝ) ^ L * q) :
    ∃ j < L, (2 : ℝ) ^ j * q < a ∧ a ≤ (2 : ℝ) ^ (j + 1) * q := by
  induction L with
  | zero => simp only [pow_zero, one_mul] at hL; exact (ha.not_ge hL).elim
  | succ L ih =>
    by_cases h : a ≤ (2 : ℝ) ^ L * q
    · obtain ⟨j, hj, h₁, h₂⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, h₁, h₂⟩
    · exact ⟨L, Nat.lt_succ_self L, lt_of_not_ge h, hL⟩

/-- A kernel bounded by a constant at distances up to `q` and by inverse
square distance afterwards is bounded by the dyadic square majorant. -/
theorem le_oppositeSquareEnvelope_of_dist {B q a : ℝ} {L : ℕ} {z : ℝ × ℝ}
    (hB : 0 ≤ B) (hq : 0 < q) (hx : z.1 ≤ 0) (hy : 0 ≤ z.2)
    (hL : z.2 - z.1 ≤ (2 : ℝ) ^ L * q)
    (hNear : z.2 - z.1 ≤ q → a ≤ B / q ^ 2)
    (hAway : q < z.2 - z.1 → a ≤ B / (z.2 - z.1) ^ 2) :
    a ≤ oppositeSquareEnvelope B q L z := by
  have hsq {r : ℝ} (hr : z.2 - z.1 ≤ r) : z ∈ oppositeSquare r := by
    unfold oppositeSquare
    exact ⟨⟨by linarith only [hr, hy], hx⟩, hy, by linarith only [hr, hx]⟩
  have hnon {j : ℕ} : 0 ≤ (oppositeSquare ((2 : ℝ) ^ (j + 1) * q)).indicator
      (fun _ => B / ((2 : ℝ) ^ j * q) ^ 2) z :=
    indicator_nonneg (fun _ _ => div_nonneg hB (sq_nonneg _)) z
  unfold oppositeSquareEnvelope
  by_cases hq' : z.2 - z.1 ≤ q
  · rw [indicator_of_mem (hsq hq')]
    exact (hNear hq').trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hnon))
  · have hq'' := lt_of_not_ge hq'
    obtain ⟨j, hj, hsmall, hbig⟩ := exists_dyadic_bracket hq'' L hL
    have hOne : B / ((2 : ℝ) ^ j * q) ^ 2 ≤ ∑ l ∈ Finset.range L,
        (oppositeSquare ((2 : ℝ) ^ (l + 1) * q)).indicator
          (fun _ => B / ((2 : ℝ) ^ l * q) ^ 2) z := by
      have h := Finset.single_le_sum (fun l (_ : l ∈ Finset.range L) => hnon (j := l))
        (Finset.mem_range.mpr hj)
      rwa [indicator_of_mem (hsq hbig)] at h
    have hPow : 0 < (2 : ℝ) ^ j * q := by positivity
    have hDen := pow_le_pow_left₀ hPow.le hsmall.le 2
    exact (hAway hq'').trans ((div_le_div_of_nonneg_left hB (by positivity) hDen).trans
      (hOne.trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => div_nonneg hB (sq_nonneg _)) z))))

end LevyProbe
