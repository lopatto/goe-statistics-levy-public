module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local reciprocal-gap part of the weighted finite-speed estimate in LSY v4, §4.1. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: summation by parts for an antisymmetric reciprocal gap.
With the denominator oriented as `x i - x j`, the cutoff-difference term has
`ψ i - ψ j`. Both sums run over ordered pairs. -/
theorem shortRange_reciprocalWeight_eq (b : ι → ι → ℝ)
    (hAnti : ∀ i j, b j i = -b i j) (v ψ : ι → ℝ) :
    (∑ i, ∑ j, b i j * v i ^ 2 * ψ i) =
      ((∑ i, ∑ j, b i j * ψ i * (v i ^ 2 - v j ^ 2)) +
       (∑ i, ∑ j, b i j * v i ^ 2 * (ψ i - ψ j))) / 2 := by
  have hSwap : (∑ i, ∑ j, b i j * ψ i * v j ^ 2) =
      -(∑ i, ∑ j, b i j * v i ^ 2 * ψ j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hAnti i j]
    ring
  have hMul (i j : ι) : b i j * ψ i * v i ^ 2 = b i j * v i ^ 2 * ψ i := by ring
  simp only [mul_sub, Finset.sum_sub_distrib, hMul, hSwap]
  ring

private theorem shortRange_sum_weightedSquares_le (c : ι → ι → ℝ) (v : ι → ℝ)
    (C : ℝ) (hRow : ∀ i, ∑ j, c i j ≤ C) :
    (∑ i, ∑ j, c i j * v i ^ 2) ≤ C * ∑ i, v i ^ 2 := by
  simp only [← Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)

private theorem shortRange_sum_weightedPairSquares_le (c : ι → ι → ℝ) (v : ι → ℝ)
    (C : ℝ) (hSym : ∀ i j, c j i = c i j) (hRow : ∀ i, ∑ j, c i j ≤ C) :
    (∑ i, ∑ j, c i j * (v i ^ 2 + v j ^ 2)) ≤ 2 * C * ∑ i, v i ^ 2 := by
  have hSwap : (∑ i, ∑ j, c i j * v j ^ 2) = ∑ i, ∑ j, c i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    simp only [hSym]
  simp only [mul_add, Finset.sum_add_distrib, hSwap]
  linarith only [shortRange_sum_weightedSquares_le c v C hRow]

private theorem abs_mul_le_scaled_squares (a b ε : ℝ) (hε : 0 < ε) :
    |a * b| ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ε by positivity)
  rw [abs_mul, mul_add]
  have hCancel : 4 * ε * (b ^ 2 / (4 * ε)) = b ^ 2 := by field_simp
  rw [hCancel]
  have hSquare : (2 * ε * |a| - |b|) ^ 2 =
      4 * ε * (ε * a ^ 2) - 4 * ε * (|a| * |b|) + b ^ 2 := by
    rw [← sq_abs a, ← sq_abs b]
    ring
  linarith only [sq_nonneg (2 * ε * |a| - |b|), hSquare]

/-- `universalityperturbation2`: the cutoff-gradient term from local Dyson repulsion
can be absorbed into any positive fraction of the dissipation of the same edges.
The remaining loss depends only on the row mass, cutoff Lipschitz constant and weight. -/
theorem abs_shortRange_reciprocalWeight_le (c : ι → ι → ℝ) (x v ψ : ι → ℝ)
    {C N ν L ε : ℝ} (hN : 0 < N) (hν : 0 ≤ ν) (hL : 0 ≤ L) (hε : 0 < ε)
    (hSym : ∀ i j, c j i = c i j) (hc : ∀ i j, 0 ≤ c i j)
    (hRow : ∀ i, ∑ j, c i j ≤ C) (hψ : ∀ i, |ψ i| ≤ 1)
    (hLip : ∀ i j, c i j ≠ 0 → |ψ i - ψ j| ≤ L * |x i - x j|) :
    |ν * ∑ i, ∑ j, c i j / (N * (x i - x j)) * v i ^ 2 * ψ i| ≤
      ε * (∑ i, ∑ j, c i j / (N * (x i - x j)^2) * (v i - v j)^2) +
      (ν ^ 2 / (4 * ε) + ν * L / 2) * (C / N) * ∑ i, v i ^ 2 := by
  let b (i j : ι) := c i j / (N * (x i - x j))
  let q (i j : ι) := c i j / (N * (x i - x j)^2) * (v i - v j)^2
  let s (i j : ι) := ν / 2 * (b i j * ψ i * (v i ^ 2 - v j ^ 2))
  let t (i j : ι) := ν / 2 * (b i j * v i ^ 2 * (ψ i - ψ j))
  have hAnti (i j : ι) : b j i = -b i j := by
    unfold b
    rw [hSym, ← neg_sub (x i) (x j), mul_neg, div_neg]
  have hEq : ν * (∑ i, ∑ j, b i j * v i ^ 2 * ψ i) = ∑ i, ∑ j, (s i j + t i j) := by
    rw [shortRange_reciprocalWeight_eq b hAnti v ψ]
    simp only [s, t, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hs (i j : ι) : |s i j| ≤ ε * q i j +
      (ν ^ 2 / (8 * ε)) * (c i j / N) * (v i ^ 2 + v j ^ 2) := by
    let a := (v i - v j) * (x i - x j)⁻¹
    let d := ν * ψ i * (v i + v j) / 2
    have hsEq : s i j = (c i j / N) * (a * d) := by
      dsimp [s, b, a, d]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have hqEq : q i j = (c i j / N) * a ^ 2 := by
      dsimp [q, a]
      simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow]
      ring
    have hψSq : ψ i ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (ψ i)) (hψ i) 2
    have hd : d ^ 2 ≤ ν ^ 2 * (v i ^ 2 + v j ^ 2) / 2 := by
      have hPair : (v i + v j) ^ 2 ≤ 2 * (v i ^ 2 + v j ^ 2) := by
        nlinarith only [sq_nonneg (v i - v j)]
      calc
        d ^ 2 = ν ^ 2 * (ψ i ^ 2 * (v i + v j) ^ 2) / 4 := by dsimp [d]; ring
        _ ≤ ν ^ 2 * (1 * (v i + v j) ^ 2) / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hψSq (sq_nonneg _)) (sq_nonneg _)) (by norm_num)
        _ ≤ ν ^ 2 * (1 * (2 * (v i ^ 2 + v j ^ 2))) / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hPair zero_le_one) (sq_nonneg _)) (by norm_num)
        _ = _ := by ring
    have hcn : 0 ≤ c i j / N := div_nonneg (hc i j) hN.le
    have hden : 0 ≤ 4 * ε := by positivity
    rw [hsEq, hqEq, abs_mul, abs_of_nonneg hcn]
    calc
      _ ≤ (c i j / N) * (ε * a ^ 2 + d ^ 2 / (4 * ε)) :=
        mul_le_mul_of_nonneg_left (abs_mul_le_scaled_squares a d ε hε) hcn
      _ ≤ (c i j / N) * (ε * a ^ 2 + (ν ^ 2 * (v i ^ 2 + v j ^ 2) / 2) / (4 * ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hd hden)) hcn
      _ = _ := by ring
  have ht (i j : ι) : |t i j| ≤ (ν * L / 2) * (c i j / N) * v i ^ 2 := by
    have hcn : 0 ≤ c i j / N := div_nonneg (hc i j) hN.le
    by_cases hZero : c i j = 0
    · simp [t, b, hZero]
    by_cases hGap : x i - x j = 0
    · simp only [t, b, hGap, mul_zero, div_zero, zero_mul, abs_zero]
      positivity
    have hCancel := div_le_div_of_nonneg_right (hLip i j hZero) (abs_nonneg (x i - x j))
    rw [mul_div_cancel_right₀ _ (abs_ne_zero.mpr hGap)] at hCancel
    have hEq : |t i j| = (ν / 2 * (c i j / N) * v i ^ 2) *
        (|ψ i - ψ j| / |x i - x j|) := by
      dsimp [t, b]
      simp only [abs_mul, abs_div, abs_of_nonneg hν, abs_of_nonneg (hc i j),
        abs_of_pos hN, abs_of_nonneg (sq_nonneg (v i)), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hCancel (by positivity)).trans_eq (by ring)
  let cN (i j : ι) := c i j / N
  have hRowN (i : ι) : (∑ j, cN i j) ≤ C / N := by
    simp only [cN, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hRow i) (inv_nonneg.mpr hN.le)
  have hPairSum := shortRange_sum_weightedPairSquares_le cN v (C / N)
    (fun i j => by unfold cN; rw [hSym]) hRowN
  have hSingleSum := shortRange_sum_weightedSquares_le cN v (C / N) hRowN
  change |ν * ∑ i, ∑ j, b i j * v i ^ 2 * ψ i| ≤
    ε * (∑ i, ∑ j, q i j) + _
  rw [hEq]
  calc
    _ ≤ ∑ i, ∑ j, |s i j + t i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (|s i j| + |t i j|) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_add_le _ _
    _ ≤ ∑ i, ∑ j, (ε * q i j +
        ((ν ^ 2 / (8 * ε)) * (cN i j * (v i ^ 2 + v j ^ 2))) +
        ((ν * L / 2) * (cN i j * v i ^ 2))) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [cN, ← mul_assoc] using add_le_add (hs i j) (ht i j)
    _ = ε * (∑ i, ∑ j, q i j) +
        (ν ^ 2 / (8 * ε)) * (∑ i, ∑ j, cN i j * (v i ^ 2 + v j ^ 2)) +
        (ν * L / 2) * (∑ i, ∑ j, cN i j * v i ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      have hPair := mul_le_mul_of_nonneg_left hPairSum (by positivity : 0 ≤ ν ^ 2 / (8 * ε))
      have hSingle := mul_le_mul_of_nonneg_left hSingleSum (by positivity : 0 ≤ ν * L / 2)
      calc
        _ ≤ ε * (∑ i, ∑ j, q i j) + (ν ^ 2 / (8 * ε)) * (2 * (C / N) * ∑ i, v i ^ 2) +
            (ν * L / 2) * ((C / N) * ∑ i, v i ^ 2) := add_le_add (add_le_add le_rfl hPair) hSingle
        _ = _ := by ring

end LevyProbe
