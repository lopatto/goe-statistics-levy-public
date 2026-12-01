module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A right-endpoint rule using only information on the sampled interval. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

private theorem abs_right_rectangle_sub_integral {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hDeriv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hDerivCont : ContinuousOn f' (Icc a b)) :
    |(b - a) * f b - ∫ x in a..b, f x| ≤ (b - a) * ∫ x in a..b, |f' x| := by
  have hFCont : ContinuousOn f (Icc a b) := fun x hx => (hDeriv x hx).continuousAt.continuousWithinAt
  have hAbsInt := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hDerivCont.abs
  have hPoint (x : ℝ) (hx : x ∈ Icc a b) : |f b - f x| ≤ ∫ y in a..b, |f' y| := by
    have hs : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
    have hInt := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx.2 (hDerivCont.mono hs)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (hFCont.mono hs) (fun y hy => hDeriv y (hs (Ioo_subset_Icc_self hy))) hInt]
    exact (intervalIntegral.abs_integral_le_integral_abs hx.2).trans
      (intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) hAbsInt)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f b - f x) (a := a) (b := b) (C := ∫ y in a..b, |f' y|) fun x hx => by
      rw [Real.norm_eq_abs]
      exact hPoint x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hx))
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hFCont), intervalIntegral.integral_const,
    smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hBound
  rw [mul_comm (∫ y in a..b, |f' y|) (b - a)] at hBound
  exact hBound

/-- `universalityperturbation2`: a right-point rectangle sum on a flat
grid is controlled by the interval integral of the spatial derivative.
The derivative can be singular outside the sampled interval. -/
theorem abs_right_grid_sum_sub_integral_le {f f' : ℝ → ℝ} (a h : ℝ) (hh : 0 ≤ h)
    (n : ℕ) (hDeriv : ∀ x ∈ Icc a (a + (n : ℝ) * h), HasDerivAt f (f' x) x)
    (hDerivCont : ContinuousOn f' (Icc a (a + (n : ℝ) * h))) :
    |h * (∑ k ∈ Finset.range n, f (a + ((k + 1 : ℕ) : ℝ) * h)) -
      ∫ x in a..(a + (n : ℝ) * h), f x| ≤
      h * ∫ x in a..(a + (n : ℝ) * h), |f' x| := by
  let grid (k : ℕ) : ℝ := a + (k : ℝ) * h
  have hMono : Monotone grid := fun i j hij => by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh)
  have hStep (k : ℕ) : grid (k + 1) - grid k = h := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    ring
  have h0 : grid 0 = a := by simp [grid]
  have hN : grid n = a + (n : ℝ) * h := rfl
  have hFCont : ContinuousOn f (Icc a (grid n)) := fun x hx =>
    (hDeriv x hx).continuousAt.continuousWithinAt
  have hCell (k : ℕ) (hk : k < n) : Icc (grid k) (grid (k + 1)) ⊆ Icc a (grid n) := by
    apply Icc_subset_Icc
    rw [← h0]
    exact hMono (Nat.zero_le _)
    exact hMono (by omega)
  have hLocal (k : ℕ) (hk : k < n) :
      uIcc (grid k) (grid (k + 1)) ⊆ Icc a (grid n) := by
    rw [uIcc_of_le (hMono (Nat.le_succ k))]
    exact hCell k hk
  have hSplitF : (∑ k ∈ Finset.range n, ∫ x in grid k..grid (k + 1), f x) =
      ∫ x in a..(a + (n : ℝ) * h), f x := by
    simpa only [h0, hN] using intervalIntegral.sum_integral_adjacent_intervals
      (a := grid) (n := n) (fun k hk => (hFCont.mono (hLocal k hk)).intervalIntegrable (μ := volume))
  have hSplitAbs : (∑ k ∈ Finset.range n, ∫ x in grid k..grid (k + 1), |f' x|) =
      ∫ x in a..(a + (n : ℝ) * h), |f' x| := by
    simpa only [h0, hN] using intervalIntegral.sum_integral_adjacent_intervals
      (a := grid) (n := n) (fun k hk => (hDerivCont.abs.mono (hLocal k hk)).intervalIntegrable (μ := volume))
  change |h * (∑ k ∈ Finset.range n, f (grid (k + 1))) - _| ≤ _
  rw [← hSplitF, Finset.mul_sum, ← Finset.sum_sub_distrib, ← hSplitAbs, Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range n, |h * f (grid (k + 1)) - ∫ x in grid k..grid (k + 1), f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun k hk => by
      have hSub := hCell k (Finset.mem_range.mp hk)
      simpa only [hStep k] using abs_right_rectangle_sub_integral (hMono (Nat.le_succ k))
        (fun x hx => hDeriv x (hSub hx)) (hDerivCont.mono hSub)

end LevyProbe
