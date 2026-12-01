module

public import Gaussian.GOEHermiteSkewMatrix
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Integrated Hermite ladder identities for the odd GOE correction. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped BigOperators Topology

namespace LevyProbe

private theorem integrable_hermiteDeriv (n : ℕ) : Integrable (deriv (hermiteFunction n)) := by
  rw [show deriv (hermiteFunction n) = (fun x =>
    Real.sqrt ((n : ℝ) / 2) * hermiteFunction (n - 1) x -
      Real.sqrt (((n : ℝ) + 1) / 2) * hermiteFunction (n + 1) x) from funext (deriv_hermiteFunction n)]
  exact ((integrable_hermiteFunction _).const_mul _).sub ((integrable_hermiteFunction _).const_mul _)

private theorem integral_hermiteDeriv_eq_zero (n : ℕ) :
    (∫ x, deriv (hermiteFunction n) x) = 0 := by
  have h := (hermiteSchwartzMap n).tendsto_cocompact
  simp only [coe_hermiteSchwartzMap] at h
  simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto
    (fun x => (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt)
    (integrable_hermiteDeriv n) (h.mono_left atBot_le_cocompact) (h.mono_left atTop_le_cocompact)

private theorem integral_hermiteDeriv_Ioi_zero (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), deriv (hermiteFunction n) x) = -hermiteFunction n 0 := by
  have h := (hermiteSchwartzMap n).tendsto_cocompact
  simp only [coe_hermiteSchwartzMap] at h
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ => (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt)
    (integrable_hermiteDeriv n).integrableOn (h.mono_left atTop_le_cocompact)

private theorem integral_hermiteDeriv_ladder (n : ℕ) (μ : Measure ℝ)
    (h : ∀ j : ℕ, Integrable (hermiteFunction j) μ) :
    (∫ x, deriv (hermiteFunction n) x ∂μ) =
      Real.sqrt ((n : ℝ) / 2) * (∫ x, hermiteFunction (n - 1) x ∂μ) -
        Real.sqrt (((n : ℝ) + 1) / 2) * (∫ x, hermiteFunction (n + 1) x ∂μ) := by
  simp_rw [deriv_hermiteFunction]
  rw [integral_sub ((h _).const_mul _) ((h _).const_mul _), integral_const_mul, integral_const_mul]

/-- `universalityperturbation2`: the full even Hermite integrals have an exact
positive two-step recurrence for the augmented odd skew moment. -/
theorem integral_hermiteFunction_even_ladder (m : ℕ) :
    Real.sqrt ((2 * (m : ℝ) + 2) / 2) * (∫ x, hermiteFunction (2 * (m + 1)) x) =
      Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (∫ x, hermiteFunction (2 * m) x) := by
  have h := integral_hermiteDeriv_ladder (2 * m + 1) volume integrable_hermiteFunction
  rw [integral_hermiteDeriv_eq_zero,
    show 2 * m + 1 - 1 = 2 * m by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h
  push_cast at h
  rw [show 2 * (m : ℝ) + 1 + 1 = 2 * (m : ℝ) + 2 by ring] at h
  linarith only [h]

/-- `universalityperturbation2`: the half-line Hermite integrals satisfy the
ladder with the evaluation at the finite endpoint as its forcing term. -/
theorem integral_hermiteFunction_Ioi_zero_ladder (n : ℕ) :
    Real.sqrt (((n : ℝ) + 1) / 2) * (∫ x in Ioi (0 : ℝ), hermiteFunction (n + 1) x) =
      Real.sqrt ((n : ℝ) / 2) * (∫ x in Ioi (0 : ℝ), hermiteFunction (n - 1) x) +
        hermiteFunction n 0 := by
  have h := integral_hermiteDeriv_ladder n (volume.restrict (Ioi 0))
    (fun j => (integrable_hermiteFunction j).integrableOn)
  change (∫ x in Ioi (0 : ℝ), deriv (hermiteFunction n) x) = _ at h
  rw [integral_hermiteDeriv_Ioi_zero] at h
  linarith only [h]

/-- `universalityperturbation2`: the last-mode integral in the odd augmented
skew matrix is strictly positive. -/
theorem integral_hermiteFunction_even_pos (m : ℕ) :
    0 < ∫ x, hermiteFunction (2 * m) x := by
  induction m with
  | zero =>
    have h : (fun x : ℝ => hermiteFunction 0 x) =
        fun x => Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (Real.sqrt Real.pi) := by
      funext x
      rw [hermiteFunction_zero]
      congr 2
      ring
    rw [Nat.mul_zero,h,integral_div,integral_gaussian]
    positivity
  | succ m hm =>
    have hl := integral_hermiteFunction_even_ladder m
    have hRight : 0 < Real.sqrt ((2 * (m : ℝ) + 1) / 2) * (∫ x, hermiteFunction (2 * m) x) := by
      positivity
    rw [← hl] at hRight
    exact pos_of_mul_pos_right hRight (Real.sqrt_nonneg _)

private theorem sum_hermiteDerivativeMatrix_mul_function {n : ℕ} (j : Fin n) (y : ℝ) :
    (∑ i : Fin n, hermiteDerivativeMatrix n i j * hermiteFunction i y) =
      deriv (hermiteFunction j) y +
        if j.val + 1 = n then Real.sqrt ((n : ℝ) / 2) * hermiteFunction n y else 0 := by
  have hLeft : HasDerivAt
      (fun z => ∑ i : Fin n, hermiteDerivativeMatrix n i j * hermiteSignPrimitive i z)
      (∑ i : Fin n, hermiteDerivativeMatrix n i j * hermiteFunction i y) y := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_hermiteSignPrimitive i y).const_mul _
  have hEq := funext (sum_hermiteDerivativeMatrix_mul_sign j)
  rw [hEq] at hLeft
  refine hLeft.unique ?_
  have hRight := (hasDerivAt_hermiteFunction j y).differentiableAt.hasDerivAt
  by_cases hj : j.val + 1 = n
  · simp only [hj, ite_true]
    exact hRight.add ((hasDerivAt_hermiteSignPrimitive n y).const_mul _)
  · simpa only [hj, ite_false, add_zero] using hRight

/-- `universalityperturbation2`: the Hermite derivative matrix applied to the
vector of full-line Hermite integrals has only one nonzero possible coordinate. -/
theorem hermiteDerivativeMatrix_mulVec_integral {n : ℕ} (j : Fin n) :
    (hermiteDerivativeMatrix n).mulVec (fun i : Fin n => ∫ y, hermiteFunction i y) j =
      -(if j.val + 1 = n then Real.sqrt ((n : ℝ) / 2) * (∫ y, hermiteFunction n y) else 0) := by
  have h : (∑ i : Fin n, hermiteDerivativeMatrix n i j * (∫ y, hermiteFunction i y)) =
      if j.val + 1 = n then Real.sqrt ((n : ℝ) / 2) * (∫ y, hermiteFunction n y) else 0 := by
    have hI := integral_finsetSum Finset.univ (f := fun i : Fin n => fun y =>
      hermiteDerivativeMatrix n i j * hermiteFunction i y)
        (fun i _ => (integrable_hermiteFunction i).const_mul _)
    simp only [integral_const_mul] at hI
    rw [← hI]
    simp_rw [sum_hermiteDerivativeMatrix_mul_function]
    by_cases hj : j.val + 1 = n
    · simp only [hj, ite_true]
      rw [integral_add (integrable_hermiteDeriv j) ((integrable_hermiteFunction n).const_mul _),
        integral_hermiteDeriv_eq_zero, zero_add, integral_const_mul]
    · simp only [hj, ite_false, add_zero, integral_hermiteDeriv_eq_zero]
  change (∑ i : Fin n, hermiteDerivativeMatrix n j i * (∫ y, hermiteFunction i y)) = _
  simp_rw [show ∀ i : Fin n, hermiteDerivativeMatrix n j i = -hermiteDerivativeMatrix n i j
    from hermiteDerivativeMatrix_skew n j, neg_mul, Finset.sum_neg_distrib, h]

/-- `universalityperturbation2`: a reciprocal fourth-root lower bound for the
last-mode normalization in the odd Hermite kernel. -/
theorem integral_hermiteFunction_even_four_lower (m : ℕ) :
    (∫ x, hermiteFunction 0 x) ^ 4 ≤
      (4 * (m : ℝ) + 1) * (∫ x, hermiteFunction (2 * m) x) ^ 4 := by
  induction m with
  | zero => simp
  | succ m hm =>
    let u := ∫ x, hermiteFunction (2 * m) x
    let v := ∫ x, hermiteFunction (2 * (m + 1)) x
    let A := (2 * (m : ℝ) + 1) / 2
    let B := (2 * (m : ℝ) + 2) / 2
    have hA : 0 < A := by unfold A; positivity
    have hB : 0 < B := by unfold B; positivity
    have hRec : Real.sqrt B * v = Real.sqrt A * u := integral_hermiteFunction_even_ladder m
    have hRec₂ := congrArg (fun w : ℝ => w ^ 2) hRec
    change (Real.sqrt B * v) ^ 2 = (Real.sqrt A * u) ^ 2 at hRec₂
    rw [mul_pow, mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le] at hRec₂
    have hRec₄ : B ^ 2 * v ^ 4 = A ^ 2 * u ^ 4 := by
      have h := congrArg (fun w : ℝ => w ^ 2) hRec₂
      simpa only [mul_pow, ← pow_mul] using h
    have hCoeff : B ^ 2 * (4 * (m : ℝ) + 1) ≤ A ^ 2 * (4 * (m : ℝ) + 5) := by
      unfold A B
      ring_nf
      norm_num
    refine hm.trans ?_
    change (4 * (m : ℝ) + 1) * u ^ 4 ≤ (4 * ((m + 1 : ℕ) : ℝ) + 1) * v ^ 4
    rw [Nat.cast_add, Nat.cast_one, show 4 * ((m : ℝ) + 1) + 1 = 4 * (m : ℝ) + 5 by ring]
    apply le_of_mul_le_mul_left _ (show 0 < B ^ 2 by positivity)
    calc
      _ = (B ^ 2 * (4 * (m : ℝ) + 1)) * u ^ 4 := by ring
      _ ≤ (A ^ 2 * (4 * (m : ℝ) + 5)) * u ^ 4 := mul_le_mul_of_nonneg_right hCoeff (by positivity)
      _ = (4 * (m : ℝ) + 5) * (A ^ 2 * u ^ 4) := by ring
      _ = _ := by rw [← hRec₄]; ring

end LevyProbe
