module

public import Gaussian.ShortRangeDuhamelIteration
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matrix mass estimates for the ordered-time Duhamel remainder.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Function
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem sum_abs_intervalIntegral_le {s t : ℝ} (hst : s ≤ t) {m : ℝ → ℝ}
    (hm : IntervalIntegrable m volume s t) (G : ι → ℝ → ℝ)
    (hG : ∀ i, ContinuousOn (G i) (Icc s t))
    (hSum : ∀ u ∈ Icc s t, (∑ i, |G i u|) ≤ m u) :
    (∑ i, |∫ u in s..t, G i u|) ≤ ∫ u in s..t, m u := by
  have hContinuous : ContinuousOn (fun u => ∑ i, |G i u|) (Icc s t) :=
    continuousOn_finsetSum _ fun i _ => (hG i).abs
  calc
    _ ≤ ∑ i, ∫ u in s..t, |G i u| :=
      Finset.sum_le_sum fun i _ => intervalIntegral.abs_integral_le_integral_abs hst
    _ = ∫ u in s..t, ∑ i, |G i u| := by
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        ContinuousOn.intervalIntegrable_of_Icc hst (hG i).abs)]
    _ ≤ _ := intervalIntegral.integral_mono_on hst
      (ContinuousOn.intervalIntegrable_of_Icc hst hContinuous) hm hSum

/-- Both matrix mass bounds pass through the Duhamel integral. -/
theorem shortRangeDuhamelIntegral_absSumBound {a b s t : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U F : ℝ → ℝ → Matrix ι ι ℝ}
    (hst : (s, t) ∈ shortRangeTimeTriangle a b)
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hF : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 i j) (shortRangeTimeTriangle a b))
    {m : ℝ → ℝ} (hm : IntervalIntegrable m volume s t)
    (hBound : ∀ u ∈ Icc s t, MatrixAbsSumBound (F u t * R u * U s u) (m u)) :
    MatrixAbsSumBound (shortRangeDuhamelIntegral R U F s t) (∫ u in s..t, m u) := by
  refine ⟨intervalIntegral.integral_nonneg hst.2.1 (fun u hu => (hBound u hu).nonneg), ?_, ?_⟩
  · intro i
    exact sum_abs_intervalIntegral_le hst.2.1 hm (fun j u => (F u t * R u * U s u) i j)
      (fun j => continuousOn_shortRangeDuhamelIntegrand hst hR hU hF i j)
      (fun u hu => (hBound u hu).row i)
  · intro j
    exact sum_abs_intervalIntegral_le hst.2.1 hm (fun i u => (F u t * R u * U s u) i j)
      (fun i => continuousOn_shortRangeDuhamelIntegrand hst hR hU hF i j)
      (fun u hu => (hBound u hu).column j)

/-- The volume factor of a further ordered-time integral. -/
theorem integral_shortRangeTimePower_div_factorial (s t : ℝ) (n : ℕ) :
    (∫ u in s..t, (t - u)^n / (n.factorial : ℝ)) =
      (t - s)^(n+1) / ((n+1).factorial : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u^n) (a := s) (b := t) t
  rw [sub_self, integral_pow, zero_pow (by omega : n + 1 ≠ 0), sub_zero] at h
  rw [intervalIntegral.integral_div, h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem integral_shortRange_remainder_majorant (r s t : ℝ) (n : ℕ) :
    (∫ u in s..t, r * ((r * (t - u))^n / (n.factorial : ℝ))) =
      (r * (t - s))^(n+1) / ((n+1).factorial : ℝ) := by
  have h (u : ℝ) : r * ((r * (t - u))^n / (n.factorial : ℝ)) =
      r^(n+1) * ((t - u)^n / (n.factorial : ℝ)) := by
    rw [mul_pow, pow_succ r]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_shortRangeTimePower_div_factorial, mul_pow]
  ring

/-- `universalityperturbation2`: normalized left and right kernels and a
uniform bound on the omitted jump mass give a factorial time-simplex
bound on the remaining term in (4.58)–(4.61). -/
theorem iterate_shortRangeDuhamelIntegral_absSumBound {a b : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U F : ℝ → ℝ → Matrix ι ι ℝ}
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hF : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 i j) (shortRangeTimeTriangle a b))
    {r : ℝ} (hRMass : ∀ u ∈ Icc a b, MatrixAbsSumBound (R u) r)
    (hUMass : ∀ p ∈ shortRangeTimeTriangle a b, MatrixAbsSumBound (U p.1 p.2) 1)
    (hFMass : ∀ p ∈ shortRangeTimeTriangle a b, MatrixAbsSumBound (F p.1 p.2) 1)
    (n : ℕ) {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b) :
    MatrixAbsSumBound (((shortRangeDuhamelIntegral R U)^[n] F) s t) ((r * (t - s))^n / (n.factorial : ℝ)) := by
  induction n generalizing s t with
  | zero => simpa only [Function.iterate_zero, Function.id_def, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] using hFMass (s,t) hst
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let m (u : ℝ) := r * ((r * (t - u))^n / (n.factorial : ℝ))
    have hm : Continuous m := by dsimp [m]; fun_prop
    have hBound (u : ℝ) (hu : u ∈ Icc s t) :
        MatrixAbsSumBound (((shortRangeDuhamelIntegral R U)^[n] F) u t * R u * U s u) (m u) := by
      have hu' : u ∈ Icc a b := ⟨hst.1.trans hu.1, hu.2.trans hst.2.2⟩
      have hF := ih (s := u) (t := t) ⟨hu'.1, hu.2, hst.2.2⟩
      have hProd := (hF.mul (hRMass u hu')).mul (hUMass (s,u) ⟨hst.1, hu.1, hu'.2⟩)
      simpa only [m, mul_one, mul_comm ((r * (t - u))^n / (n.factorial : ℝ)) r] using hProd
    have hInt := shortRangeDuhamelIntegral_absSumBound hst hR hU
      (continuousOn_iterate_shortRangeDuhamelIntegral hR hU hF n) (hm.intervalIntegrable s t) hBound
    rw [show (∫ u in s..t, m u) = _ from integral_shortRange_remainder_majorant r s t n] at hInt
    exact hInt

end LevyProbe
