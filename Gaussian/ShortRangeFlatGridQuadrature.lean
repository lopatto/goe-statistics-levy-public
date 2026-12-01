module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The flat-grid quadrature error controlled by the integrated first derivative. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

private theorem abs_left_rectangle_sub_integral {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hDeriv : ∀ x, HasDerivAt f (f' x) x) (hDerivCont : Continuous f') :
    |(b - a) * f a - ∫ x in a..b, f x| ≤ (b - a) * ∫ x in a..b, |f' x| := by
  have hFCont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hDeriv x).continuousAt
  have hAbsInt := hDerivCont.abs.intervalIntegrable (μ := volume) a b
  have hPoint (x : ℝ) (hx : x ∈ Icc a b) : |f a - f x| ≤ ∫ y in a..b, |f' y| := by
    rw [abs_sub_comm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      hFCont.continuousOn (fun y _ => hDeriv y) (hDerivCont.intervalIntegrable a x)]
    exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) hAbsInt)
  have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f a - f x) (a := a) (b := b) (C := ∫ y in a..b, |f' y|) fun x hx => by
      rw [Real.norm_eq_abs]
      exact hPoint x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hx))
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
    (hFCont.intervalIntegrable a b), intervalIntegral.integral_const, smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hBound
  rw [mul_comm (∫ y in a..b, |f' y|) (b - a)] at hBound
  exact hBound

/-- `universalityperturbation2`: the rectangular rule on the flat particle
grid has error at most the mesh size times the integral of the absolute
first derivative. This gives the normalization estimate used in LSY v4
(3.102) once applied to the sampled smooth transition kernel. -/
theorem abs_flatGrid_sum_sub_integral_le {f f' : ℝ → ℝ} (a h : ℝ) (hh : 0 ≤ h)
    (n : ℕ) (hDeriv : ∀ x, HasDerivAt f (f' x) x) (hDerivCont : Continuous f') :
    |h * (∑ k ∈ Finset.range n, f (a + (k : ℝ) * h)) -
      ∫ x in a..(a + (n : ℝ) * h), f x| ≤
      h * ∫ x in a..(a + (n : ℝ) * h), |f' x| := by
  let grid (k : ℕ) : ℝ := a + (k : ℝ) * h
  have hStep (k : ℕ) : grid (k + 1) - grid k = h := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    ring
  have hMono (k : ℕ) : grid k ≤ grid (k + 1) := sub_nonneg.mp ((hStep k).symm ▸ hh)
  have hFCont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hDeriv x).continuousAt
  have hSplitF : (∑ k ∈ Finset.range n, ∫ x in grid k..grid (k + 1), f x) =
      ∫ x in a..(a + (n : ℝ) * h), f x := by
    simpa only [grid, Nat.cast_zero, zero_mul, add_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := grid) (n := n)
        (fun k _ => hFCont.intervalIntegrable (grid k) (grid (k + 1))))
  have hSplitAbs : (∑ k ∈ Finset.range n, ∫ x in grid k..grid (k + 1), |f' x|) =
      ∫ x in a..(a + (n : ℝ) * h), |f' x| := by
    simpa only [grid, Nat.cast_zero, zero_mul, add_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := grid) (n := n)
        (fun k _ => hDerivCont.abs.intervalIntegrable (grid k) (grid (k + 1))))
  change |h * (∑ k ∈ Finset.range n, f (grid k)) - _| ≤ _
  rw [← hSplitF, Finset.mul_sum, ← Finset.sum_sub_distrib, ← hSplitAbs, Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range n, |h * f (grid k) - ∫ x in grid k..grid (k + 1), f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      simpa only [hStep k] using abs_left_rectangle_sub_integral (hMono k) hDeriv hDerivCont

/-- `universalityperturbation2`: the error in approximating the full
mass by grid samples equals the local quadrature error plus the omitted
mass beyond the outer cells. -/
theorem abs_flatGrid_sum_sub_mass_le {f f' : ℝ → ℝ} (a h : ℝ) (hh : 0 ≤ h)
    (n : ℕ) (hDeriv : ∀ x, HasDerivAt f (f' x) x) (hDerivCont : Continuous f')
    (hInt : Integrable f) (hDerivInt : Integrable f')
    (hNonneg : ∀ x, 0 ≤ f x) :
    |h * (∑ k ∈ Finset.range n, f (a + (k : ℝ) * h)) - ∫ x, f x| ≤
      h * (∫ x, |f' x|) + ∫ x in (Ioc a (a + (n : ℝ) * h))ᶜ, f x := by
  let b := a + (n : ℝ) * h
  have hab : a ≤ b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
  have hSplit : (∫ x in a..b, f x) + (∫ x in (Ioc a b)ᶜ, f x) = ∫ x, f x := by
    rw [intervalIntegral.integral_of_le hab, integral_add_compl measurableSet_Ioc hInt]
  have hRect := abs_flatGrid_sum_sub_integral_le a h hh n hDeriv hDerivCont
  have hError : (∫ x in a..b, |f' x|) ≤ ∫ x, |f' x| := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hDerivInt.abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hOmitted : 0 ≤ ∫ x in (Ioc a b)ᶜ, f x := setIntegral_nonneg measurableSet_Ioc.compl
    (fun x _ => hNonneg x)
  rw [← hSplit]
  let S := h * ∑ k ∈ Finset.range n, f (a + (k : ℝ) * h)
  let T := ∫ x in a..b, f x
  let U := ∫ x in (Ioc a b)ᶜ, f x
  have hU : 0 ≤ U := hOmitted
  change |S - (T + U)| ≤ h * (∫ x, |f' x|) + U
  rw [sub_add_eq_sub_sub]
  calc
    _ ≤ |S - T| + U := by simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hU] using abs_sub_le (S - T) 0 U
    _ ≤ _ := add_le_add (hRect.trans (mul_le_mul_of_nonneg_left hError hh)) le_rfl

end LevyProbe
