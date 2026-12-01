module

public import Gaussian.SchurWickCubicConditioning
public import Gaussian.DeformedShiftDenominatorRowMoments

/-! The signed LSY Schur cubic keeps the stronger trace scale needed in (6.61). -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace LevyProbe

private theorem norm_trace_mul_le_sqrt_frobenius
    {J : Type*} [Fintype J] (A B : Matrix J J ℂ) :
    ‖(A*B).trace‖ ≤ Real.sqrt (squaredFrobenius A)*Real.sqrt (squaredFrobenius B) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (J × J))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  simp only [Fintype.sum_prod_type] at h
  rw [Finset.sum_comm (f := fun j k => ‖B k j‖^2)] at h
  calc
    _ ≤ ∑ j, ∑ k, ‖A j k‖*‖B k j‖ := by
      unfold Matrix.trace Matrix.diag
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simpa only [Matrix.mul_apply,norm_mul] using norm_sum_le Finset.univ (fun k => A j k*B k j)
    _ ≤ _ := h

/-- The genuine cavity resolvent cube costs only two inverse heights
against the normalized Ward trace. -/
theorem norm_trace_cube_minorResolvent_le_abs_im_normalizedTrace
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ‖((minorResolvent w i E η)^3).trace‖ ≤
      (n : ℝ)*|(normalizedMinorResolventTrace w i E η).im|/|η|^2 := by
  let G := minorResolvent w i E η
  have hf : Real.sqrt (squaredFrobenius (G*G)) ≤ ‖G‖*Real.sqrt (squaredFrobenius G) := by
    have h := Real.sqrt_le_sqrt (squaredFrobenius_mul_left G G)
    simpa only [Real.sqrt_mul (sq_nonneg ‖G‖),Real.sqrt_sq (norm_nonneg G)] using h
  change ‖(G^3).trace‖ ≤ _
  rw [pow_succ,pow_two]
  calc
    _ ≤ Real.sqrt (squaredFrobenius (G*G))*Real.sqrt (squaredFrobenius G) :=
      norm_trace_mul_le_sqrt_frobenius _ _
    _ ≤ (‖G‖*Real.sqrt (squaredFrobenius G))*Real.sqrt (squaredFrobenius G) :=
      mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)
    _ = ‖G‖*squaredFrobenius G := by
      rw [mul_assoc,← pow_two,Real.sq_sqrt (squaredFrobenius_nonneg G)]
    _ ≤ |η|⁻¹*squaredFrobenius G :=
      mul_le_mul_of_nonneg_right (opNorm_minorResolvent_le_inv_abs_height w i E hη) (squaredFrobenius_nonneg G)
    _ = _ := by
      rw [squaredFrobenius_minorResolvent_eq_abs_im_normalizedTrace w i E hη]
      ring

/-- The signed cubic under the actual Gaussian minor phase is of order
`t^3/(n^2 |η|^2)` times the expected Ward density. -/
theorem norm_integral_mul_cube_gaussianSchurFluctuation_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : 0 ≤ C) (hTb : ∀ w, ‖T w‖ ≤ C)
    (hQ : Integrable (fun w => ‖gaussianSchurFluctuation w t i ∅ z.re z.im‖^3) (gaussianFrom u t)) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    ‖∫ w, W w*(Q w)^3 ∂μ‖ ≤
      (8*t^3*C/((n : ℝ)^2*|z.im|^2))*
        ∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂μ := by
  intro μ W Q
  let R (w : UpperEntries n) := minorResolvent w i z.re z.im
  let J := {j : Fin n // j ≠ i}
  let X (w : UpperEntries n) := |(normalizedMinorResolventTrace w i z.re z.im).im|
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hR (j k : J) : Measurable (fun w => R w j k) := measurable_minorResolvent_apply i j k z.re hz
  have hSym (w : UpperEntries n) (j k : J) : R w j k=R w k j :=
    congrArg (fun M : Matrix J J ℂ => M k j) (transpose_minorResolvent_eq_self_of_ne w i z.re hz)
  have hMask (w : UpperEntries n) : R (zeroSites w {i})=R w := minorResolvent_zeroSites_singleton w i z.re z.im
  have hEq (w : UpperEntries n) :
      realRowQuadraticForm (R (zeroSites w {i})) (fun j => symmetricFill w i j)-
        ((t/(n : ℝ) : ℝ):ℂ)*(R (zeroSites w {i})).trace = Q w := by
    rw [hMask]
    simp only [Q,R,gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hz]
  have hMeas : Measurable Q := by
    rw [show Q = (fun w => realRowQuadraticForm (R (zeroSites w {i})) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ):ℂ)*(R (zeroSites w {i})).trace) from funext fun w => (hEq w).symm]
    exact measurable_centeredGaussianRowForm (fun w => R (zeroSites w {i})) (fun w j => symmetricFill w i j)
      (t/(n : ℝ)) (fun j k => (hR j k).comp (measurable_zeroSites {i}))
      (fun j => measurable_pi_apply (rowUpperIndex i j.val))
  have hQi : Integrable (fun w => (Q w)^3) μ := hQ.mono' (hMeas.pow_const 3).aestronglyMeasurable
    (ae_of_all _ fun w => (norm_pow (Q w) 3).le)
  have hWi : Integrable (fun w => W w*(Q w)^3) μ :=
    hQi.bdd_mul (hT.comp (measurable_zeroSites {i})).aestronglyMeasurable (ae_of_all _ fun w => hTb _)
  have h := integral_mul_cube_gaussianMinorRowCentered_eq_trace u hu i ht R hR hSym T hT
  dsimp only at h
  simp only [hEq] at h
  simp only [hMask] at h
  rw [h hWi,norm_mul,norm_mul, norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ t/(n : ℝ))]
  have hX : Integrable X μ := integrable_abs_im_normalizedMinorResolventTrace u i t hz
  have hTr : ‖∫ w, W w*((R w)^3).trace ∂μ‖ ≤ (C*(n : ℝ)/|z.im|^2)*(∫ w, X w ∂μ) := by
    refine (norm_integral_le_of_norm_le (hX.const_mul (C*(n : ℝ)/|z.im|^2)) (ae_of_all _ fun w => ?_)).trans_eq ?_
    · rw [norm_mul]
      refine (mul_le_mul (hTb _) (norm_trace_cube_minorResolvent_le_abs_im_normalizedTrace w i z.re hz)
        (norm_nonneg _) hC).trans_eq ?_
      dsimp only [X]
      ring
    · rw [integral_const_mul]
  norm_num only [Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left hTr (by positivity)).trans_eq ?_
  field_simp [hN.ne']
  ring

end LevyProbe
