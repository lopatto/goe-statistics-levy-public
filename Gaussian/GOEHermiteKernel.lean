module

public import Gaussian.GOEHermite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Central bounds for the finite even-GOE Hermite matrix kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators Interval

namespace LevyProbe

private theorem sum_inv_sqrt_succ_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (Real.sqrt ((j : ℝ) + 1))⁻¹) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hroot : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hmono := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
    have hterm : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
      rw [inv_eq_one_div, div_le_iff₀ hroot]
      have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)
      have ht := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
      have hmul := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hmono)
      nlinarith only [hs, ht, hmul]
    rw [Finset.sum_range_succ, Nat.cast_succ]
    exact (add_le_add ih hterm).trans_eq (by ring)

private theorem abs_hermiteFunction_mul_le (j : ℕ) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |hermiteFunction j x * hermiteFunction j y| ≤
      8 * hermiteFunction 0 0 ^ 2 / Real.sqrt ((j : ℝ) + 1) := by
  have ha := (hermiteFunction_local_sq_bounds j hx).1
  have hb := (hermiteFunction_local_sq_bounds j hy).1
  have hab := sq_nonneg (|hermiteFunction j x| - |hermiteFunction j y|)
  rw [abs_mul]
  nlinarith only [ha, hb, hab, sq_abs (hermiteFunction j x), sq_abs (hermiteFunction j y)]

private theorem abs_hermiteFunction_mul_deriv_le (j : ℕ) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |hermiteFunction j x * deriv (hermiteFunction j) y| ≤ 6 * hermiteFunction 0 0 ^ 2 := by
  let S := Real.sqrt ((j : ℝ) + 1)
  let C := hermiteFunction 0 0 ^ 2
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hC : 0 ≤ C := sq_nonneg _
  have hprod := mul_le_mul (hermiteFunction_local_sq_bounds j hx).1
    (hermiteFunction_local_sq_bounds j hy).2 (sq_nonneg _) (by positivity)
  change hermiteFunction j x ^ 2 * deriv (hermiteFunction j) y ^ 2 ≤ (8 * C / S) * (4 * C * S) at hprod
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow]
  refine hprod.trans ?_
  calc
    _ = 32 * C ^ 2 := by field_simp [hS.ne']; ring
    _ ≤ _ := by change 32 * C ^ 2 ≤ (6 * C) ^ 2; nlinarith [sq_nonneg C]

private theorem abs_hermiteFunction_le (j : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |hermiteFunction j x| ≤ Real.sqrt (8 * hermiteFunction 0 0 ^ 2) := by
  have hroot : 1 ≤ Real.sqrt ((j : ℝ) + 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ (j : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) j])
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs]
  exact (hermiteFunction_local_sq_bounds j hx).1.trans
    (div_le_self (by positivity) hroot)

private theorem abs_le_half_of_mem_uIcc {x y t : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2)
    (ht : t ∈ uIcc x y) : |t| ≤ 1 / 2 := by
  rcases abs_le.mp hx with ⟨hxl, hxu⟩
  rcases abs_le.mp hy with ⟨hyl, hyu⟩
  exact abs_le.mpr ⟨(le_min hxl hyl).trans ht.1, ht.2.trans (max_le hxu hyu)⟩

/-- `universalityperturbation3`: the primitive of a Hermite function vanishing at the origin. -/
def hermitePrimitive (n : ℕ) (y : ℝ) : ℝ := ∫ t in 0..y, hermiteFunction n t

/-- `universalityperturbation3`: the local primitive has the Hermite function as its derivative. -/
theorem hasDerivAt_hermitePrimitive (n : ℕ) (y : ℝ) :
    HasDerivAt (hermitePrimitive n) (hermiteFunction n y) y := by
  have hf := continuous_hermiteFunction n
  exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem abs_hermitePrimitive_le (n : ℕ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |hermitePrimitive n y| ≤ Real.sqrt (8 * hermiteFunction 0 0 ^ 2) * |y| := by
  unfold hermitePrimitive
  simpa only [Real.norm_eq_abs, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
      (f := hermiteFunction n) (C := Real.sqrt (8 * hermiteFunction 0 0 ^ 2)) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact abs_hermiteFunction_le n (abs_le_half_of_mem_uIcc (by norm_num) hy (uIoc_subset_uIcc ht))))

/-- `universalityperturbation3`: the scalar kernel `S_N` at even size on the oscillator coordinates.
For even `n`, parity identifies `ε φ_n(y)` with the primitive based at zero. -/
def goeHermiteS (n : ℕ) (x y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, hermiteFunction j x * hermiteFunction j y) +
    Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x * hermitePrimitive n y

/-- `universalityperturbation3`: the upper-right block `-∂_y S_N`. -/
def goeHermiteSD (n : ℕ) (x y : ℝ) : ℝ :=
  -((∑ j ∈ Finset.range n, hermiteFunction j x * deriv (hermiteFunction j) y) +
    Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x * hermiteFunction n y)

/-- `universalityperturbation3`: the upper-right block is the negative derivative in `y`. -/
theorem hasDerivAt_goeHermiteS_right (n : ℕ) (x y : ℝ) :
    HasDerivAt (goeHermiteS n x) (-goeHermiteSD n x y) y := by
  unfold goeHermiteS goeHermiteSD
  rw [neg_neg]
  have hsum : HasDerivAt (fun z => ∑ j ∈ Finset.range n, hermiteFunction j x * hermiteFunction j z)
      (∑ j ∈ Finset.range n, hermiteFunction j x * deriv (hermiteFunction j) y) y := by
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hasDerivAt_hermiteFunction j y).differentiableAt.hasDerivAt).const_mul _
  exact hsum.add ((hasDerivAt_hermitePrimitive n y).const_mul _)

/-- `universalityperturbation3`: the first `n` Hermite modes give an `O(√n)`
projection kernel uniformly in the central window. -/
theorem abs_hermiteProjectionKernel_le (n : ℕ) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |∑ j ∈ Finset.range n, hermiteFunction j x * hermiteFunction j y| ≤
      16 * hermiteFunction 0 0 ^ 2 * Real.sqrt n := by
  let C := hermiteFunction 0 0 ^ 2
  calc
    _ ≤ ∑ j ∈ Finset.range n, |hermiteFunction j x * hermiteFunction j y| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le (Finset.range n) (fun j => hermiteFunction j x * hermiteFunction j y)
    _ ≤ ∑ j ∈ Finset.range n, 8 * C * (Real.sqrt ((j : ℝ) + 1))⁻¹ :=
      Finset.sum_le_sum fun j _ => by simpa only [div_eq_mul_inv] using abs_hermiteFunction_mul_le j hx hy
    _ = 8 * C * (∑ j ∈ Finset.range n, (Real.sqrt ((j : ℝ) + 1))⁻¹) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le n) (show 0 ≤ 8 * C by positivity)
      linarith

/-- `universalityperturbation3`: the scalar even-GOE kernel is `O(√n)` near the center. -/
theorem abs_goeHermiteS_le (n : ℕ) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |goeHermiteS n x y| ≤ 20 * hermiteFunction 0 0 ^ 2 * Real.sqrt n := by
  let C := hermiteFunction 0 0 ^ 2
  let D := Real.sqrt (8 * C)
  have hC : 0 ≤ C := sq_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD₂ : D ^ 2 = 8 * C := Real.sq_sqrt (by positivity)
  have hsum := abs_hermiteProjectionKernel_le n hx hy
  have hsqrt : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hprim : |hermitePrimitive n y| ≤ D / 2 :=
    (abs_hermitePrimitive_le n hy).trans
      ((mul_le_mul_of_nonneg_left hy hD).trans_eq (by ring))
  have hcorr : |Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n-1) x * hermitePrimitive n y| ≤
      4 * C * Real.sqrt n := by
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt n * D) * (D / 2) :=
        mul_le_mul (mul_le_mul hsqrt (abs_hermiteFunction_le (n-1) hx) (abs_nonneg _) (Real.sqrt_nonneg _))
          hprim (abs_nonneg _) (by positivity)
      _ = _ := by nlinarith [congrArg (fun a : ℝ => a * Real.sqrt n) hD₂]
  unfold goeHermiteS
  exact (abs_add_le ..).trans ((add_le_add hsum hcorr).trans_eq (by dsimp [C]; ring))

/-- `universalityperturbation3`: the differentiated block is `O(n)` near the center. -/
theorem abs_goeHermiteSD_le {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |goeHermiteSD n x y| ≤ 14 * hermiteFunction 0 0 ^ 2 * (n : ℝ) := by
  let C := hermiteFunction 0 0 ^ 2
  let D := Real.sqrt (8 * C)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hD₂ : D ^ 2 = 8 * C := Real.sq_sqrt (by dsimp [C]; positivity)
  have hsum : |∑ j ∈ Finset.range n, hermiteFunction j x * deriv (hermiteFunction j) y| ≤ 6 * C * n := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, |hermiteFunction j x * deriv (hermiteFunction j) y| := by
        simpa only [Real.norm_eq_abs] using
          norm_sum_le (Finset.range n) (fun j => hermiteFunction j x * deriv (hermiteFunction j) y)
      _ ≤ ∑ _j ∈ Finset.range n, 6 * C := Finset.sum_le_sum fun j _ => abs_hermiteFunction_mul_deriv_le j hx hy
      _ = _ := by simp [mul_comm]
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : Real.sqrt ((n : ℝ) / 2) ≤ n := (Real.sqrt_le_iff).2
    ⟨Nat.cast_nonneg _, by nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) (Nat.cast_nonneg (α := ℝ) n)]⟩
  have hcorr : |Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n-1) x * hermiteFunction n y| ≤ 8 * C * n := by
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ ((n : ℝ) * D) * D :=
        mul_le_mul (mul_le_mul hsqrt (abs_hermiteFunction_le (n-1) hx) (abs_nonneg _) (Nat.cast_nonneg _))
          (abs_hermiteFunction_le n hy) (abs_nonneg _) (by positivity)
      _ = _ := by nlinarith [congrArg (fun a : ℝ => a * (n : ℝ)) hD₂]
  unfold goeHermiteSD
  rw [abs_neg]
  exact (abs_add_le ..).trans ((add_le_add hsum hcorr).trans_eq (by dsimp [C]; ring))

/-- `universalityperturbation3`: the primitive in the lower-left block, based on its zero diagonal. -/
def goeHermiteIS (n : ℕ) (x y : ℝ) : ℝ := ∫ t in y..x, goeHermiteS n t y

/-- `universalityperturbation3`: the primitive block grows at most linearly over the local interval. -/
theorem abs_goeHermiteIS_le (n : ℕ) {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |goeHermiteIS n x y| ≤ 20 * hermiteFunction 0 0 ^ 2 * Real.sqrt n * |x - y| := by
  unfold goeHermiteIS
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (f := fun t => goeHermiteS n t y) (C := 20 * hermiteFunction 0 0 ^ 2 * Real.sqrt n) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact abs_goeHermiteS_le n (abs_le_half_of_mem_uIcc hy hx (uIoc_subset_uIcc ht)) hy))

end LevyProbe
