module

public import Gaussian.DeformedShiftT2DeletionKernel
public import Gaussian.DeformedShiftT2LinearReflection
import Gaussian.DiagonalResolventComplex

/-! Both native spectral arguments and the characteristic frequency
reflect together in the actual signed T2 deletion kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

/-- Reflection leaves the exact stable T2 contour kernel at the
opposite real characteristic frequency. -/
theorem deformedShiftT2DeletionKernel_conj {n : ℕ}
    (u : UpperEntries n) (t : ℝ) (f : ℝ → ℝ) (s : ℝ) {z q : ℂ}
    (hq : q.im ≠ 0) :
    deformedShiftT2DeletionKernel u t f s (conj z) (conj q) =
      conj (deformedShiftT2DeletionKernel u t f (-s) z q) := by
  let μ := gaussianFrom u t
  let W (i : Fin n) := deformedShiftT2OuterWeight u t f i s (conj z)
  let V (i : Fin n) := deformedShiftT2OuterWeight u t f i (-s) z
  have hW (i : Fin n) : (fun w => conj (W i w)) = V i := by
    funext w
    have hA : deformedShiftSchurDenominator w i (conj z).re (conj z).im =
        conj (deformedShiftSchurDenominator w i z.re z.im) := by
      have h := diagonalResolventComplex_conj w i z
      unfold diagonalResolventComplex at h
      simp only [deformedShiftSchurDenominator,h,map_neg,map_inv₀]
    have hP : conj (deformedShiftMinorPhase μ f i s w) = deformedShiftMinorPhase μ f i (-s) w := by
      simp only [deformedShiftMinorPhase,conj_shiftSpectralPhase]
    unfold W V deformedShiftT2OuterWeight
    rw [hA,deformedShiftMeanSchurDenominator_conj,map_mul,map_sub,hP,
      Complex.conj_conj,Complex.conj_conj]
  have hQ : deformedShiftExpectedSchurResponse u t (conj z) =
      conj (deformedShiftExpectedSchurResponse u t z) := by
    simp only [deformedShiftExpectedSchurResponse,deformedShiftMeanSchurDenominator_conj,map_mul,
      map_sum,map_div₀,map_inv₀,map_pow,Complex.conj_ofReal,Complex.conj_natCast]
  unfold deformedShiftT2DeletionKernel
  rw [hQ,map_div₀,map_sub,map_one,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (deformedShiftComplexDeletionCovariance μ i (W i) (conj q)-
      deformedShiftT2LinearDeletion u t i (W i) (conj q))/
      (deformedShiftMeanSchurDenominator u i t (conj z))^2 =
    conj ((deformedShiftComplexDeletionCovariance μ i (V i) q-
      deformedShiftT2LinearDeletion u t i (V i) q)/(deformedShiftMeanSchurDenominator u i t z)^2)
  rw [deformedShiftT2_deletionResidual_conj u t i (W i) hq,hW,
    deformedShiftMeanSchurDenominator_conj,map_div₀,map_pow]

end LevyProbe
