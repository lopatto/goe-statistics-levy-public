module

public import Gaussian.ShortRangeDuhamelIntegral
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! Iterating the finite Duhamel identity on the ordered time triangle. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Function
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- The Duhamel integral at ordered times uses only the restriction of
its left integrand to the time triangle. -/
theorem shortRangeDuhamelIntegral_congr {a b s t : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U F G : ℝ → ℝ → Matrix ι ι ℝ}
    (hEq : ∀ p ∈ shortRangeTimeTriangle a b, F p.1 p.2 = G p.1 p.2)
    (hst : (s, t) ∈ shortRangeTimeTriangle a b) :
    shortRangeDuhamelIntegral R U F s t = shortRangeDuhamelIntegral R U G s t := by
  ext i j
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hst.2.1] at hu
  exact congrArg (fun A : Matrix ι ι ℝ => (A * R u * U s u) i j)
    (hEq (u, t) ⟨hst.1.trans hu.1, hu.2, hst.2.2⟩)

/-- The Duhamel integral is additive on continuous integrands. -/
theorem shortRangeDuhamelIntegral_add {a b s t : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U F G : ℝ → ℝ → Matrix ι ι ℝ}
    (hst : (s, t) ∈ shortRangeTimeTriangle a b)
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hF : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hG : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2 i j) (shortRangeTimeTriangle a b)) :
    shortRangeDuhamelIntegral R U (F + G) s t =
      shortRangeDuhamelIntegral R U F s t + shortRangeDuhamelIntegral R U G s t := by
  ext i j
  simp only [shortRangeDuhamelIntegral, Matrix.add_apply, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add
    (ContinuousOn.intervalIntegrable_of_Icc hst.2.1 (continuousOn_shortRangeDuhamelIntegrand hst hR hU hF i j))
    (ContinuousOn.intervalIntegrable_of_Icc hst.2.1 (continuousOn_shortRangeDuhamelIntegrand hst hR hU hG i j))

/-- `universalityperturbation2`: all finite Duhamel iterates are jointly
continuous on the ordered time triangle. -/
theorem continuousOn_iterate_shortRangeDuhamelIntegral {a b : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U F : ℝ → ℝ → Matrix ι ι ℝ}
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hF : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (n : ℕ) (i j : ι) :
    ContinuousOn (fun p : ℝ × ℝ => ((shortRangeDuhamelIntegral R U)^[n] F) p.1 p.2 i j)
      (shortRangeTimeTriangle a b) := by
  induction n generalizing i j with
  | zero => exact hF i j
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact continuousOn_shortRangeDuhamelIntegral hR hU ih i j

/-- `universalityperturbation2`: a single Duhamel identity yields the
exact expansion through every finite number of insertions and the
remaining term with the full left kernel. This is LSY v4 (4.58). -/
theorem shortRangeDuhamel_expand {a b : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U V : ℝ → ℝ → Matrix ι ι ℝ}
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hV : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hIdentity : ∀ p ∈ shortRangeTimeTriangle a b,
      V p.1 p.2 = U p.1 p.2 + shortRangeDuhamelIntegral R U V p.1 p.2)
    (M : ℕ) {s t : ℝ} (hst : (s, t) ∈ shortRangeTimeTriangle a b) :
    V s t =
      (∑ j ∈ Finset.range (M + 1), ((shortRangeDuhamelIntegral R U)^[j] U) s t) +
        ((shortRangeDuhamelIntegral R U)^[M + 1] V) s t := by
  let A := shortRangeDuhamelIntegral R U
  have hContU (n : ℕ) := continuousOn_iterate_shortRangeDuhamelIntegral hR hU hU n
  have hContV (n : ℕ) := continuousOn_iterate_shortRangeDuhamelIntegral hR hU hV n
  have hStep (n : ℕ) : ∀ p ∈ shortRangeTimeTriangle a b,
      (A^[n] V) p.1 p.2 = (A^[n] U) p.1 p.2 + (A^[n+1] V) p.1 p.2 := by
    induction n with
    | zero => exact hIdentity
    | succ n ih =>
      intro p hp
      simp only [Function.iterate_succ_apply' A]
      have hC : A (A^[n] V) p.1 p.2 = A ((A^[n] U) + (A^[n+1] V)) p.1 p.2 :=
        shortRangeDuhamelIntegral_congr ih hp
      have hL : A ((A^[n] U) + (A^[n+1] V)) p.1 p.2 =
          A (A^[n] U) p.1 p.2 + A (A^[n+1] V) p.1 p.2 :=
        shortRangeDuhamelIntegral_add hp hR hU (hContU n) (hContV (n+1))
      exact (hC.trans hL).trans (by rw [Function.iterate_succ_apply' A])
  change V s t = (∑ j ∈ Finset.range (M + 1), (A^[j] U) s t) + (A^[M+1] V) s t
  induction M with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, Function.iterate_zero, Function.id_def,
      Function.iterate_one] using hIdentity (s,t) hst
  | succ M hPrev =>
    rw [Finset.sum_range_succ, add_assoc, ← hStep (M+1) (s,t) hst]
    exact hPrev

variable [DecidableEq ι]

/-- The exact finite backward/forward variation identity written with
the tail generator matrix. -/
theorem ShortRangeKernelOn.duhamel_matrix {a b : ℝ}
    {cut tail : ℝ → ι → ι → ℝ} {U V : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn cut a b U)
    (hV : ShortRangeKernelOn (fun u i j => cut u i j + tail u i j) a b V)
    (hCut : ∀ i j, ContinuousOn (fun u => cut u i j) (Icc a b))
    (hTail : ∀ i j, ContinuousOn (fun u => tail u i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, cut u i j + tail u i j = cut u j i + tail u j i)
    {s t : ℝ} (hst : (s, t) ∈ shortRangeTimeTriangle a b) :
    V s t = U s t + shortRangeDuhamelIntegral (fun u => shortRangeGeneratorMatrix (tail u)) U V s t := by
  ext i j
  have hs : s ∈ Icc a b := ⟨hst.1, hst.2.1.trans hst.2.2⟩
  have ht : t ∈ Icc s b := ⟨hst.2.1, hst.2.2⟩
  have h := hU.duhamel_truncation hV hCut hTail hSym hs ht i j
  simp_rw [← shortRangeGeneratorMatrix_mulVec, Matrix.mulVec_mulVec] at h
  simpa only [shortRangeDuhamelIntegral, Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

end LevyProbe
