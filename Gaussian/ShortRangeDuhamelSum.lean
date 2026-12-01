module

public import Gaussian.ShortRangeDuhamelSpatialTail
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the spatial Duhamel contributions and the time-simplex remainder. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Function
open scoped BigOperators Matrix

namespace LevyProbe

/-- `universalityperturbation2`: the spatial coefficients in the finite
Duhamel sum are bounded by the exponential series. The large-jump term
comes with a single time factor, as in LSY v4 (4.62). -/
theorem sum_shortRangeDuhamelTailCoeff_le {r leakage gap time : ℝ}
    (hr : 0 ≤ r) (hLeakage : 0 ≤ leakage) (hGap : 0 ≤ gap) (hTime : 0 ≤ time) (M : ℕ) :
    (∑ n ∈ Finset.range (M+1), shortRangeDuhamelTailCoeff r leakage gap n *
      (time^n / (n.factorial : ℝ))) ≤
      (leakage + (leakage * r + gap) * time) * Real.exp (r * time) := by
  let d (n : ℕ) := (r * time)^n / (n.factorial : ℝ)
  let e (n : ℕ) := (n : ℝ) * (leakage * r + gap) * r^(n-1) * (time^n / (n.factorial : ℝ))
  have hSplit (n : ℕ) : shortRangeDuhamelTailCoeff r leakage gap n * (time^n / (n.factorial : ℝ)) =
      leakage * d n + e n := by
    cases n with
    | zero => simp [shortRangeDuhamelTailCoeff, e, d]
    | succ n =>
      simp only [shortRangeDuhamelTailCoeff, d, e, Nat.cast_succ, Nat.succ_sub_one, mul_pow, pow_succ]
      ring
  have he₀ : e 0 = 0 := by simp [e]
  have he (n : ℕ) : e (n+1) = ((leakage * r + gap) * time) * d n := by
    have hk : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [e, d, Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul,
      mul_pow, pow_succ]
    field_simp [hk, hf]
  simp only [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_succ' e M, he₀, add_zero]
  simp only [he, ← Finset.mul_sum]
  have hD (n : ℕ) : (∑ k ∈ Finset.range n, d k) ≤ Real.exp (r * time) :=
    Real.sum_le_exp_of_nonneg (mul_nonneg hr hTime) n
  exact (add_le_add (mul_le_mul_of_nonneg_left (hD (M+1)) hLeakage)
    (mul_le_mul_of_nonneg_left (hD M) (by positivity))).trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: one-sided finite speed for the shorter
kernel and a bulk-corridor bound on the omitted generator yield a
far-entry estimate for the longer kernel. The remaining term is
bounded by the time-simplex volume (LSY v4 (4.54)–(4.62)). -/
theorem abs_shortRangeKernel_entry_le_of_duhamel_cuts {a b : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U V : ℝ → ℝ → Matrix ι ι ℝ}
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hV : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hIdentity : ∀ p ∈ shortRangeTimeTriangle a b,
      V p.1 p.2 = U p.1 p.2 + shortRangeDuhamelIntegral R U V p.1 p.2)
    {r leakage gap : ℝ} (hr : 0 ≤ r) (hLeakage : 0 ≤ leakage) (hGap : 0 ≤ gap)
    (hRMass : ∀ u ∈ Icc a b, MatrixAbsSumBound (R u) r)
    (hUMass : ∀ p ∈ shortRangeTimeTriangle a b, MatrixAbsSumBound (U p.1 p.2) 1)
    (hVMass : ∀ p ∈ shortRangeTimeTriangle a b, MatrixAbsSumBound (V p.1 p.2) 1)
    (i j : ι) (far : ℕ → Finset ι) (near : ℕ → ι → Finset ι) (M : ℕ)
    (hj : ∀ n ≤ M, j ∈ far n)
    (hStart : ∀ p ∈ shortRangeTimeTriangle a b, ∀ k ∈ far 0, |U p.1 p.2 i k| ≤ leakage)
    (hUSmall : ∀ n < M, ∀ p ∈ shortRangeTimeTriangle a b, ∀ k ∈ far (n+1),
      ∀ l ∉ near n k, |U p.1 p.2 l k| ≤ leakage)
    (hRSmall : ∀ n < M, ∀ u ∈ Icc a b, ∀ k ∈ far (n+1),
      ∀ l ∈ near n k, ∀ m ∉ far n, |R u m l| ≤ gap)
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b) :
    |V s t i j| ≤
      (leakage + (leakage * r + gap) * (t-s)) * Real.exp (r * (t-s)) +
        (r*(t-s))^(M+1) / ((M+1).factorial : ℝ) := by
  have hExpand := congrArg (fun A : Matrix ι ι ℝ => A i j) (shortRangeDuhamel_expand hR hU hV hIdentity M hst)
  simp only [Matrix.add_apply, Matrix.sum_apply] at hExpand
  rw [hExpand]
  have hTerm (n : ℕ) (hn : n ∈ Finset.range (M+1)) :
     |((shortRangeDuhamelIntegral R U)^[n] U) s t i j| ≤
       shortRangeDuhamelTailCoeff r leakage gap n * ((t - s)^n / (n.factorial : ℝ)) := by
    have hn' : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact abs_iterate_shortRangeDuhamelIntegral_entry_le_of_cuts hR hU hr hLeakage hGap hRMass
      hUMass i far near M hStart hUSmall hRSmall n hn' hst j (hj n hn')
  have hRem := (iterate_shortRangeDuhamelIntegral_absSumBound hR hU hV hRMass hUMass hVMass (M+1) hst).entry i j
  apply (abs_add_le _ _).trans
  exact add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hTerm).trans (sum_shortRangeDuhamelTailCoeff_le hr hLeakage hGap
      (sub_nonneg.mpr hst.2.1) M))) hRem

end LevyProbe
