module

public import Gaussian.DeformedShiftT2HolomorphicLinear
public import Gaussian.DeformedShiftDeletionReflection
public import Gaussian.DeformedShiftSchurQuadratic
import Gaussian.DiagonalResolventComplex

/-! The inner T2 error reflects with the conjugated complex Schur weight. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate

namespace LevyProbe

private theorem minorResolvent_entry_conj {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) (j k : {a : Fin n // a ≠ i}) :
    minorResolvent w i (conj z).re (conj z).im j k = conj (minorResolvent w i z.re z.im j k) := by
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  let A := (complexifiedMatrix w).submatrix e e
  have hA : Aᴴ = A := (complexifiedMatrix_isHermitian w).submatrix e
  have hId (v : ℂ) : minorResolvent w i v.re v.im = (A-v • 1)⁻¹ := by
    unfold minorResolvent A
    rw [Complex.re_add_im]
  have hConj : minorResolvent w i (conj z).re (conj z).im = (minorResolvent w i z.re z.im)ᴴ := by
    rw [hId,hId,Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,hA]
    rfl
  have hSym : minorResolvent w i z.re z.im k j = minorResolvent w i z.re z.im j k :=
    congrArg (fun M : Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} ℂ => M j k)
      (transpose_minorResolvent_eq_self_of_ne w i z.re hz)
  rw [hConj,Matrix.conjTranspose_apply,hSym]
  rfl

/-- The centered Schur response and its expectations can use
conjugation without changing the real deleted row. -/
theorem deformedShiftSchurTraceResponse_conj {n : ℕ} (w : UpperEntries n) (i : Fin n)
    {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftSchurTraceResponse w i (conj z).re (conj z).im =
      conj (deformedShiftSchurTraceResponse w i z.re z.im) := by
  unfold deformedShiftSchurTraceResponse
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow]
  congr 1
  unfold Matrix.mulVec dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  change minorResolvent w i (conj z).re (conj z).im j k*complexifiedMatrix w k i =
    conj (minorResolvent w i z.re z.im j k)*conj (complexifiedMatrix w k i)
  rw [minorResolvent_entry_conj w i hz j k]
  simp [complexifiedMatrix]

private theorem deformedShiftSchurDenominator_conj_point {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (z : ℂ) :
    deformedShiftSchurDenominator w i (conj z).re (conj z).im =
      conj (deformedShiftSchurDenominator w i z.re z.im) := by
  have h : diagonalResolvent w i (conj z).re (conj z).im =
      conj (diagonalResolvent w i z.re z.im) := diagonalResolventComplex_conj w i z
  simp only [deformedShiftSchurDenominator,h,map_neg,map_inv₀]

private theorem integral_mul_centered_conj {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W F : Ω → ℂ) (a : ℂ) :
    (∫ w, W w*(conj (F w)-conj a) ∂μ) = conj (∫ w, conj (W w)*(F w-a) ∂μ) := by
  rw [← integral_conj]
  simp only [map_mul,map_sub,Complex.conj_conj]

/-- Reflection of the genuine deletion covariance conjugates the
outer weight. The Bochner conjugation applies to the actual complex
Schur weight, including when it is only square integrable. -/
theorem deformedShiftComplexDeletionCovariance_conj_weight {n : ℕ}
    (μ : Measure (UpperEntries n)) (i : Fin n) (W : UpperEntries n → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftComplexDeletionCovariance μ i W (conj z) =
      conj (deformedShiftComplexDeletionCovariance μ i (fun w => conj (W w)) z) := by
  unfold deformedShiftComplexDeletionCovariance
  simp_rw [deformedShiftDeletionTrace_conj i hz,integral_conj]
  exact integral_mul_centered_conj μ W (deformedShiftDeletionTrace i z) _

/-- The exact expected-denominator linear subtraction obeys the same
conjugated-weight reflection as the genuine deletion covariance. -/
theorem deformedShiftT2LinearDeletion_conj {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (i : Fin n) (W : UpperEntries n → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftT2LinearDeletion u t i W (conj z) =
      conj (deformedShiftT2LinearDeletion u t i (fun w => conj (W w)) z) := by
  let μ := gaussianFrom u t
  let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
  let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let a₀ := deformedShiftMeanSchurDenominator u i t z
  let b := ∫ w, B w ∂μ
  have hB (w : UpperEntries n) :
      deformedShiftSchurTraceResponse w i (conj z).re (conj z).im = conj (B w) :=
    deformedShiftSchurTraceResponse_conj w i hz
  have hA (w : UpperEntries n) :
      deformedShiftSchurDenominator w i (conj z).re (conj z).im = conj (A w) :=
    deformedShiftSchurDenominator_conj_point w i z
  have hMean : deformedShiftMeanSchurDenominator u i t (conj z) = conj a₀ :=
    deformedShiftMeanSchurDenominator_conj u i t z
  have hBMean : (∫ w, deformedShiftSchurTraceResponse w i (conj z).re (conj z).im ∂μ) = conj b := by
    simp_rw [hB,integral_conj]
    rfl
  unfold deformedShiftT2LinearDeletion
  dsimp only
  change -(∫ w, W w*(deformedShiftSchurTraceResponse w i (conj z).re (conj z).im-
      (∫ v, deformedShiftSchurTraceResponse v i (conj z).re (conj z).im ∂μ)) ∂μ)/
      deformedShiftMeanSchurDenominator u i t (conj z)+
    (1+(∫ w, deformedShiftSchurTraceResponse w i (conj z).re (conj z).im ∂μ))/
      (deformedShiftMeanSchurDenominator u i t (conj z))^2*
      (∫ w, W w*(deformedShiftSchurDenominator w i (conj z).re (conj z).im-
        deformedShiftMeanSchurDenominator u i t (conj z)) ∂μ) =
    conj (-(∫ w, conj (W w)*(B w-b) ∂μ)/a₀+
      (1+b)/a₀^2*(∫ w, conj (W w)*(A w-a₀) ∂μ))
  rw [hMean,hBMean]
  simp_rw [hB,hA,integral_mul_centered_conj]
  simp only [map_add,map_neg,map_div₀,map_one,map_pow,map_mul]

/-- Both terms of the analytic inner error reflect with the same
conjugated outer Schur weight. -/
theorem deformedShiftT2_deletionResidual_conj {n : ℕ} (u : UpperEntries n) (t : ℝ)
    (i : Fin n) (W : UpperEntries n → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftComplexDeletionCovariance (gaussianFrom u t) i W (conj z)-
      deformedShiftT2LinearDeletion u t i W (conj z) =
      conj (deformedShiftComplexDeletionCovariance (gaussianFrom u t) i (fun w => conj (W w)) z-
        deformedShiftT2LinearDeletion u t i (fun w => conj (W w)) z) := by
  rw [deformedShiftComplexDeletionCovariance_conj_weight _ _ _ hz,
    deformedShiftT2LinearDeletion_conj u t i W hz,map_sub]

end LevyProbe
