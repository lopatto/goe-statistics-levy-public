module

public import Gaussian.ShortRangeDuhamelRemainder
public import Gaussian.ShortRangeDuhamelCut
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative far-entry bounds for finite Duhamel terms. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Function
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem MatrixAbsSumBound.transpose_of_bound {A : Matrix ι ι ℝ} {a : ℝ}
    (h : MatrixAbsSumBound A a) : MatrixAbsSumBound Aᵀ a := ⟨h.nonneg, h.column, h.row⟩

/-- The crossing estimate with the newly appended kernel on the right. -/
theorem abs_shortRangeDuhamelCut_mul_right_le {U R A : Matrix ι ι ℝ} {r a : ℝ}
    (hU : MatrixAbsSumBound U 1) (hR : MatrixAbsSumBound R r) (hA : MatrixAbsSumBound A a)
    (near far : Finset ι) (i j : ι) {leakage gap tail : ℝ}
    (hLeakage : 0 ≤ leakage) (hGap : 0 ≤ gap) (hTail : 0 ≤ tail)
    (hUFar : ∀ k ∉ near, |U k j| ≤ leakage)
    (hRCross : ∀ k ∈ near, ∀ l ∉ far, |R l k| ≤ gap)
    (hAFar : ∀ l ∈ far, |A i l| ≤ tail) :
    |(A * R * U) i j| ≤ leakage * r * a + gap * a + r * tail := by
  have h := abs_shortRangeDuhamelCut_mul_le hU.transpose_of_bound hR.transpose_of_bound
    hA.transpose_of_bound near far j i hLeakage hGap hTail hUFar hRCross hAFar
  simpa only [← Matrix.transpose_mul, Matrix.transpose_apply, ← mul_assoc, one_mul] using h

/-- `universalityperturbation2`: spatial coefficients for the number
of omitted-generator insertions. The two terms account for cutoff
leakage and a large omitted jump, respectively. -/
def shortRangeDuhamelTailCoeff (r leakage gap : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * leakage * r^n + (n : ℝ) * gap * r^(n-1)

private theorem shortRangeDuhamelTailCoeff_succ (r leakage gap : ℝ) (n : ℕ) :
    shortRangeDuhamelTailCoeff r leakage gap (n+1) =
      leakage * r * r^n + gap * r^n + r * shortRangeDuhamelTailCoeff r leakage gap n := by
  cases n with
  | zero => simp [shortRangeDuhamelTailCoeff]; ring
  | succ n =>
    simp only [shortRangeDuhamelTailCoeff, Nat.cast_succ, Nat.succ_sub_one]
    simp only [pow_succ]
    ring

/-- `universalityperturbation2`: iterating the spatial cut estimate and
integrating each ordered time gives the finite Duhamel term estimate
in LSY v4 (4.62)–(4.74). Each cutoff entry and each omitted jump is
controlled only where it crosses the relevant cut. -/
theorem abs_iterate_shortRangeDuhamelIntegral_entry_le_of_cuts {a b : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    {r leakage gap : ℝ} (hr : 0 ≤ r) (hLeakage : 0 ≤ leakage) (hGap : 0 ≤ gap)
    (hRMass : ∀ u ∈ Icc a b, MatrixAbsSumBound (R u) r)
    (hUMass : ∀ p ∈ shortRangeTimeTriangle a b, MatrixAbsSumBound (U p.1 p.2) 1)
    (i : ι) (far : ℕ → Finset ι) (near : ℕ → ι → Finset ι) (limit : ℕ)
    (hStart : ∀ p ∈ shortRangeTimeTriangle a b, ∀ j ∈ far 0, |U p.1 p.2 i j| ≤ leakage)
    (hUSmall : ∀ n < limit, ∀ p ∈ shortRangeTimeTriangle a b, ∀ j ∈ far (n+1),
      ∀ k ∉ near n j, |U p.1 p.2 k j| ≤ leakage)
    (hRSmall : ∀ n < limit, ∀ u ∈ Icc a b, ∀ j ∈ far (n+1),
      ∀ k ∈ near n j, ∀ l ∉ far n, |R u l k| ≤ gap)
    (n : ℕ) (hn : n ≤ limit) {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b) (j : ι) (hj : j ∈ far n) :
    |((shortRangeDuhamelIntegral R U)^[n] U) s t i j| ≤
      shortRangeDuhamelTailCoeff r leakage gap n * ((t - s)^n / (n.factorial : ℝ)) := by
  induction n generalizing s t j with
  | zero => simpa [shortRangeDuhamelTailCoeff] using hStart (s,t) hst j hj
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let F := (shortRangeDuhamelIntegral R U)^[n] U
    let c := shortRangeDuhamelTailCoeff r leakage gap n
    let p (u : ℝ) := (t - u)^n / (n.factorial : ℝ)
    let g (u : ℝ) := (F u t * R u * U s u) i j
    let B := shortRangeDuhamelTailCoeff r leakage gap (n+1)
    have hc : 0 ≤ c := by dsimp [c, shortRangeDuhamelTailCoeff]; positivity
    have hB : B = leakage * r * r^n + gap * r^n + r * c := shortRangeDuhamelTailCoeff_succ r leakage gap n
    have hPoint (u : ℝ) (hu : u ∈ Icc s t) : |g u| ≤ B * p u := by
      have hsu : (s,u) ∈ shortRangeTimeTriangle a b := ⟨hst.1, hu.1, hu.2.trans hst.2.2⟩
      have hut : (u,t) ∈ shortRangeTimeTriangle a b := ⟨hst.1.trans hu.1, hu.2, hst.2.2⟩
      have hu' : u ∈ Icc a b := ⟨hst.1.trans hu.1, hu.2.trans hst.2.2⟩
      have hp : 0 ≤ p u := by dsimp [p]; positivity [sub_nonneg.mpr hu.2]
      have hFMass := iterate_shortRangeDuhamelIntegral_absSumBound hR hU hU hRMass hUMass hUMass n hut
      have hM : MatrixAbsSumBound (F u t) (r^n * p u) := by
        simpa only [F, p, mul_pow, div_eq_mul_inv, mul_assoc] using hFMass
      have hTail (l : ι) (hl : l ∈ far n) : |F u t i l| ≤ c * p u := ih (by omega) hut l hl
      have hCut := abs_shortRangeDuhamelCut_mul_right_le (hUMass (s,u) hsu) (hRMass u hu') hM
        (near n j) (far n) i j hLeakage hGap (mul_nonneg hc hp)
        (hUSmall n (by omega) (s,u) hsu j hj) (hRSmall n (by omega) u hu' j hj) hTail
      refine hCut.trans_eq ?_
      rw [hB]
      ring
    have hg := continuousOn_shortRangeDuhamelIntegrand hst hR hU
      (continuousOn_iterate_shortRangeDuhamelIntegral hR hU hU n) i j
    have hp : Continuous p := by dsimp [p]; fun_prop
    have hm := intervalIntegral.integral_mono_on (μ := volume) hst.2.1
      (ContinuousOn.intervalIntegrable_of_Icc hst.2.1 hg.abs)
      ((hp.const_mul B).intervalIntegrable s t) hPoint
    rw [intervalIntegral.integral_const_mul, show (∫ u in s..t, p u) = _ from
      integral_shortRangeTimePower_div_factorial s t n] at hm
    exact (intervalIntegral.abs_integral_le_integral_abs hst.2.1).trans hm

end LevyProbe
