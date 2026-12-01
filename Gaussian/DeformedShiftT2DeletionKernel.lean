module

public import Gaussian.DeformedShiftT2NativeDeletionPointwise

/-! The actual normalized native two-height deletion remainder. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The solved Schur covariance's T2 deletion remainder, with its
outer expected denominator and loop stability kept inside the kernel. -/
def deformedShiftT2DeletionKernel {n : ℕ}
    (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (s : ℝ) (z q : ℂ) : ℂ :=
  (∑ i, (deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
    (deformedShiftT2OuterWeight u t f i s z) q-
    deformedShiftT2LinearDeletion u t i (deformedShiftT2OuterWeight u t f i s z) q)/
    (deformedShiftMeanSchurDenominator u i t z)^2)/
    (1-deformedShiftExpectedSchurResponse u t z)

end LevyProbe
