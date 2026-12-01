module

public import Gaussian.DeformedShiftT2ExpectedWickHolomorphy
public import Gaussian.DeformedShiftT2PhaseFullArea

/-! The exact solved covariance is the sum of the two actual
contraction remainders and the filled Wick kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The solved two-height covariance before the outer characteristic
scalar is inserted. -/
def deformedShiftT2SolvedInnerKernel {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (f : ℝ → ℝ) (s : ℝ) (z q : ℂ) : ℂ :=
  (∑ i, deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
    (deformedShiftT2OuterWeight u t f i s z) q/(deformedShiftMeanSchurDenominator u i t z)^2)/
    (1-deformedShiftExpectedSchurResponse u t z)

/-- The actual two-height covariance splits into its deletion
error, its Wick contribution, and the filled mean coefficient. -/
theorem deformedShiftT2SolvedInnerKernel_eq_remainders
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (s : ℝ) (z q : ℂ) :
    deformedShiftT2SolvedInnerKernel u t f s z q =
      deformedShiftT2DeletionKernel u t f s z q+
        deformedShiftT2WickRemainderFilled u t f s z q+deformedShiftT2ExpectedWick u t f s z q := by
  let μ := gaussianFrom u t
  let A (i : Fin n) := deformedShiftMeanSchurDenominator u i t z
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  let D (i : Fin n) := deformedShiftComplexDeletionCovariance μ i (deformedShiftT2OuterWeight u t f i s z) q
  let C (i : Fin n) := deformedShiftT2LinearDeletion u t i (deformedShiftT2OuterWeight u t f i s z) q
  let W := deformedShiftT2ExpectedWick u t f s z q
  change (∑ i, D i/(A i)^2)/Q =
    (∑ i, (D i-C i)/(A i)^2)/Q+((∑ i, C i/(A i)^2)/Q-W)+W
  rw [show (∑ i, (D i-C i)/(A i)^2)/Q+((∑ i, C i/(A i)^2)/Q-W)+W =
    ((∑ i, (D i-C i)/(A i)^2)+(∑ i, C i/(A i)^2))/Q by ring,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← add_div,sub_add_cancel]

/-- The full linearized phase term is the integral in the second
argument of the solved covariance, with its exact characteristic scalar. -/
theorem deformedShiftT2SolvedFullArea_eq_integral_inner
    {n : ℕ} (u : UpperEntries n) (t : ℝ) (f χ : ℝ → ℝ) (s : ℝ) (z : ℂ)
    (hI : ∀ i : Fin n, Integrable (fun p : ℝ × ℝ => helfferDbarTwice f χ p.1 p.2*
      deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
        (deformedShiftT2OuterWeight u t f i s z) ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I))) :
    deformedShiftT2SolvedFullArea u t f χ s z =
      ((s : ℂ)*Complex.I/(Complex.ofReal (2*Real.pi)))*
        ∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2*
          deformedShiftT2SolvedInnerKernel u t f s z ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I) := by
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  let A (i : Fin n) := deformedShiftMeanSchurDenominator u i t z
  let C (i : Fin n) (p : ℝ × ℝ) := deformedShiftComplexDeletionCovariance
    (gaussianFrom u t) i (deformedShiftT2OuterWeight u t f i s z) ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
  let H (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  unfold deformedShiftT2SolvedFullArea
  congr 1
  change (∑ i, (∫ p, H p*C i p)/(A i)^2)/Q =
    ∫ p, H p*((∑ i, C i p/(A i)^2)/Q)
  have hEq (p : ℝ × ℝ) : H p*((∑ i, C i p/(A i)^2)/Q) =
      (∑ i, (H p*C i p)/(A i)^2)/Q := by
    rw [← mul_div_assoc,Finset.mul_sum]
    exact congrArg (·/Q) (Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm)
  simp_rw [hEq]
  rw [integral_div,integral_finsetSum _ (fun i _ => (hI i).div_const _)]
  simp only [integral_div]
  rfl

end LevyProbe
