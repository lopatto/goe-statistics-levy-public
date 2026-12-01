module

public import Gaussian.GOEHermiteProjectionDiagonal
import Gaussian.GOEHermiteOddPrimitive
import Mathlib.Analysis.Real.Pi.Wallis

/-! Exact Wallis normalization of the GUE projection density at the center. -/

@[expose] public section

noncomputable section

open Set TauCeti

namespace LevyProbe

private def hermiteCenterFactorialRatio (m : ℕ) : ℝ :=
  ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ) ^ 2)

private theorem hermiteCenterFactorialRatio_pos (m : ℕ) : 0 < hermiteCenterFactorialRatio m := by
  unfold hermiteCenterFactorialRatio
  positivity

private theorem hermiteCenterFactorialRatio_succ (m : ℕ) :
    hermiteCenterFactorialRatio (m + 1) =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * hermiteCenterFactorialRatio m := by
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have h₂ : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hm' : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm₂ : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  unfold hermiteCenterFactorialRatio
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m,
    pow_succ (2 : ℝ) (2 * m + 1), pow_succ (2 : ℝ) (2 * m)]
  push_cast
  field_simp [hm, h₂, hm', hm₂]
  ring

private theorem hermiteFunction_even_center_square (m : ℕ) :
    hermiteFunction (2 * m) 0 ^ 2 = hermiteFunction 0 0 ^ 2 * hermiteCenterFactorialRatio m := by
  induction m with
  | zero => simp [hermiteCenterFactorialRatio]
  | succ m ih =>
    have h := congrArg (fun y : ℝ => y ^ 2) (hermiteFunction_even_center_ladder m)
    have h₁ : 0 ≤ (2 * (m : ℝ) + 2) / 2 := by positivity
    have h₂ : 0 ≤ (2 * (m : ℝ) + 1) / 2 := by positivity
    simp only [mul_pow, neg_sq, Real.sq_sqrt h₁, Real.sq_sqrt h₂] at h
    rw [hermiteCenterFactorialRatio_succ]
    have hM : (2 * (m : ℝ) + 2) / 2 ≠ 0 := by positivity
    calc
      _ = (((2 * (m : ℝ) + 1) / 2) * hermiteFunction (2 * m) 0 ^ 2) /
          ((2 * (m : ℝ) + 2) / 2) := (eq_div_iff hM).mpr (by simpa only [mul_comm] using h)
      _ = _ := by
        rw [ih]
        field_simp [show 2 * (m : ℝ) + 2 ≠ 0 by positivity]

private theorem hermiteCenterFactorialRatio_wallis (m : ℕ) :
    Real.Wallis.W m * ((2 * (m : ℝ) + 1) * hermiteCenterFactorialRatio m ^ 2) = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  unfold hermiteCenterFactorialRatio
  have h₂ : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  rw [show (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ (2 * m)) ^ 2 by rw [← pow_mul]; congr 1; omega]
  field_simp [h₂, show ((2 * m).factorial : ℝ) ≠ 0 by positivity,
    show (m.factorial : ℝ) ≠ 0 by positivity, show 2 * (m : ℝ) + 1 ≠ 0 by positivity]

private theorem hermiteFunction_odd_center_zero (m : ℕ) : hermiteFunction (2 * m + 1) 0 = 0 := by
  have h := hermiteFunction_neg (2 * m + 1) 0
  rw [neg_zero, pow_add, pow_mul] at h
  norm_num at h
  linarith only [h]

private theorem deriv_hermiteFunction_center_eq_ladder (n : ℕ) : deriv (hermiteFunction n) 0 =
    Real.sqrt (2 * (n : ℝ)) * hermiteFunction (n - 1) 0 := by
  simpa only [zero_mul, zero_add] using mul_add_deriv_hermiteFunction n 0

private theorem hermiteProjectionDiagonal_center_eq {n m : ℕ} (hn : 0 < n)
    (hm : n = 2 * m ∨ n = 2 * m + 1) :
    hermiteProjectionDiagonal n 0 = (n : ℝ) * hermiteFunction (2 * m) 0 ^ 2 := by
  rw [hermiteProjectionDiagonal_eq_hermiteFunction_energy hn, deriv_hermiteFunction_center_eq_ladder]
  rcases hm with he | ho
  · have hPrev : n - 1 = 2 * (m - 1) + 1 := by omega
    rw [hPrev, hermiteFunction_odd_center_zero, mul_zero, he]
    ring
  · have hPrev : n - 1 = 2 * m := by omega
    rw [hPrev, mul_pow, Real.sq_sqrt (by positivity), ho, hermiteFunction_odd_center_zero]
    ring

private theorem hermiteFunction_zero_center_square : hermiteFunction 0 0 ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  rw [hermiteFunction_zero, div_pow, Real.sq_sqrt (Real.sqrt_nonneg Real.pi)]
  simp

private theorem normalized_hermiteProjectionDiagonal_center_sq_eq {n m : ℕ} (hn : 0 < n)
    (hm : n = 2 * m ∨ n = 2 * m + 1) :
    (hermiteProjectionDiagonal n 0 / Real.sqrt (2 * (n : ℝ))) ^ 2 =
      (n : ℝ) / (2 * Real.pi * (2 * (m : ℝ) + 1) * Real.Wallis.W m) := by
  let P := Real.pi
  let W := Real.Wallis.W m
  let p := hermiteCenterFactorialRatio m
  let s := 2 * (m : ℝ) + 1
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hP : 0 < P := Real.pi_pos
  have hW : 0 < W := Real.Wallis.W_pos m
  have hs : 0 < s := by unfold s; positivity
  have hWallis : W * (s * p ^ 2) = 1 := hermiteCenterFactorialRatio_wallis m
  have hp : p ^ 2 = (s * W)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (mul_pos hs hW).ne').mpr
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hWallis
  rw [hermiteProjectionDiagonal_center_eq hn hm, hermiteFunction_even_center_square,
    hermiteFunction_zero_center_square, div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
    inv_pow, Real.sq_sqrt Real.pi_pos.le]
  change ((n : ℝ) ^ 2 * (P⁻¹ * p ^ 2)) / (2 * (n : ℝ)) =
    (n : ℝ) / (2 * P * s * W)
  rw [hp]
  field_simp [hn'.ne', hP.ne', hs.ne', hW.ne']

/-- Wallis bounds give a uniform inverse-size error in the normalized central
GUE density, at both matrix-size parities. -/
theorem abs_normalized_hermiteProjectionDiagonal_center_sub_inv_pi_le {n : ℕ} (hn : 0 < n) :
    |hermiteProjectionDiagonal n 0 / Real.sqrt (2 * (n : ℝ)) - Real.pi⁻¹| ≤
      ((n : ℝ) * Real.pi)⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m ∨ n = 2 * m + 1 := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, Or.inl (by omega)⟩
    · exact ⟨m, Or.inr (by omega)⟩
  let P := Real.pi
  let W := Real.Wallis.W m
  let s := 2 * (m : ℝ) + 1
  let a := hermiteProjectionDiagonal n 0 / Real.sqrt (2 * (n : ℝ))
  have hP : 0 < P := Real.pi_pos
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := by unfold s; positivity
  have hW : 0 < W := Real.Wallis.W_pos m
  have hS₁ : (n : ℝ) ≤ s := by
    rcases hm with he | he <;> unfold s <;> rw [he] <;> push_cast <;> linarith
  have hS₂ : s ≤ (n : ℝ) + 1 := by
    rcases hm with he | he <;> unfold s <;> rw [he] <;> push_cast <;> linarith
  have ha : 0 ≤ a := by
    unfold a
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    rw [hermiteProjectionDiagonal_center_eq hn hm]
    positivity
  have haSq : a ^ 2 = (n : ℝ) / (2 * P * s * W) := normalized_hermiteProjectionDiagonal_center_sq_eq hn hm
  have hDenU : (2 * P * s * W) ≤ s * P ^ 2 := by
    have h := Real.Wallis.W_le m
    change W ≤ P / 2 at h
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * P * s by positivity)).trans_eq (by ring)
  have hDenL : (s ^ 2 / (s + 1)) * P ^ 2 ≤ 2 * P * s * W := by
    have h := Real.Wallis.le_W m
    change s / (2 * (m : ℝ) + 2) * (P / 2) ≤ W at h
    have hsEq : 2 * (m : ℝ) + 2 = s + 1 := by unfold s; ring
    rw [hsEq] at h
    calc
      _ = 2 * P * s * (s / (s + 1) * (P / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hUpper : a ^ 2 ≤ (1 + (n : ℝ)⁻¹) / P ^ 2 := by
    have hr₁ : (n : ℝ) / s ≤ 1 := (div_le_one hs).mpr hS₁
    have hr₂ : (s + 1) / s ≤ 1 + (n : ℝ)⁻¹ := by
      rw [add_div, div_self hs.ne', one_div]
      exact add_le_add le_rfl ((inv_le_inv₀ hs hN).mpr hS₁)
    rw [haSq]
    calc
      _ ≤ (n : ℝ) / ((s ^ 2 / (s + 1)) * P ^ 2) :=
        div_le_div_of_nonneg_left hN.le (by positivity) hDenL
      _ = ((n : ℝ) / s * ((s + 1) / s)) / P ^ 2 := by
        field_simp [hs.ne', hP.ne', show s + 1 ≠ 0 by positivity]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg P)
        exact (mul_le_mul hr₁ hr₂ (by positivity) (by norm_num)).trans_eq (one_mul _)
  have hLower : (1 - (n : ℝ)⁻¹) / P ^ 2 ≤ a ^ 2 := by
    have hratio : 1 - (n : ℝ)⁻¹ ≤ (n : ℝ) / s := by
      refine le_trans ?_ (div_le_div_of_nonneg_left hN.le hs hS₂)
      have hN1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hN.ne', hN1]
      nlinarith
    rw [haSq]
    calc
      _ ≤ ((n : ℝ) / s) / P ^ 2 := div_le_div_of_nonneg_right hratio (sq_nonneg P)
      _ = (n : ℝ) / (s * P ^ 2) := div_div _ _ _
      _ ≤ _ := div_le_div_of_nonneg_left hN.le (by positivity) hDenU
  change |a - P⁻¹| ≤ ((n : ℝ) * P)⁻¹
  have hSquare : |a ^ 2 - (P⁻¹) ^ 2| ≤ (n : ℝ)⁻¹ / P ^ 2 := by
    rw [inv_pow]
    apply abs_le.mpr
    constructor
    · have h : (1 - (n : ℝ)⁻¹) / P ^ 2 = (P ^ 2)⁻¹ - (n : ℝ)⁻¹ / P ^ 2 := by ring
      linarith only [h, hLower]
    · have h : (1 + (n : ℝ)⁻¹) / P ^ 2 = (P ^ 2)⁻¹ + (n : ℝ)⁻¹ / P ^ 2 := by ring
      linarith only [h, hUpper]
  have hA : 0 < P⁻¹ := inv_pos.mpr hP
  have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha : P⁻¹ ≤ a + P⁻¹) (abs_nonneg (a - P⁻¹))
  have hSq : |a - P⁻¹| * (a + P⁻¹) = |a ^ 2 - (P⁻¹) ^ 2| := by
    rw [show a ^ 2 - (P⁻¹) ^ 2 = (a - P⁻¹) * (a + P⁻¹) by ring,
      abs_mul, abs_of_nonneg (add_nonneg ha hA.le)]
  rw [hSq] at h
  apply le_of_mul_le_mul_right _ hA
  refine (h.trans hSquare).trans_eq ?_
  field_simp [hN.ne', hP.ne']

end LevyProbe
