module

public import Gaussian.DeformedShiftDenominatorApproximation
public import Gaussian.DeformedShiftResponseMean
public import Gaussian.DeformedShiftDiagonalMoments

/-! Exact recentering of the A/B pair before its conditional variance evaluation in LSY (6.95). -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix ENNReal

namespace LevyProbe

/-- Ensemble-centered denominator and response products have two surviving
terms after conditioning: the off-diagonal Gaussian row contraction and the
product of the centered cavity means. The deleted diagonal term vanishes. -/
theorem integral_mul_centered_deformedShiftSchurDenominator_response_eq
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z'.re z'.im
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
    let v (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z'
    let Q₁ (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let Q₂ (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z'.re z'.im
    (∫ w, W w*((A w-(∫ q, A q ∂μ))*(B w-(∫ q, B q ∂μ))) ∂μ) =
      (∫ w, W w*(Q₁ w*Q₂ w) ∂μ)+(t : ℂ)^2*(∫ w, W w*
        ((m w-(∫ q, m q ∂μ))*(v w-(∫ q, v q ∂μ))) ∂μ) := by
  intro μ W A B m v Q₁ Q₂
  let J := {j : Fin n // j ≠ i}
  let p (w : UpperEntries n) := zeroSites w {i}
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let X (w : UpperEntries n) := (t : ℂ)*(m w-(∫ q, m q ∂μ))
  let Y (w : UpperEntries n) := (t : ℂ)*(v w-(∫ q, v q ∂μ))
  let G (w : UpperEntries n) := minorResolvent w i z'.re z'.im
  let R (w : UpperEntries n) := G w*G w
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hW : Measurable W := hT.comp (measurable_zeroSites {i})
  have hWC (w : UpperEntries n) : ‖W w‖ ≤ C := hC _
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz
  have hv : Measurable v := measurable_normalizedMinorResolventSquareTraceComplex i hz'
  have hX : Measurable X := (hm.sub_const _).const_mul _
  have hY : Measurable Y := (hv.sub_const _).const_mul _
  have hXMask (w : UpperEntries n) : X (zeroSites w {i}) = X w := by
    simp only [X,m,normalizedMinorResolventTrace,minorResolvent_zeroSites_singleton]
  have hYMask (w : UpperEntries n) : Y (zeroSites w {i}) = Y w := by
    simp only [Y,v,normalizedMinorResolventSquareTraceComplex,minorResolvent_zeroSites_singleton]
  have hm₂ : MemLp m 2 μ := (memLp_const (|z.im|⁻¹ : ℝ)).of_le hm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
  have hv₂ : MemLp v 2 μ := (memLp_const ((|z'.im|⁻¹)^2)).of_le hv.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_normalizedMinorResolventSquareTraceComplex_le w i hz')
  have hX₂ : MemLp X 2 μ := (hm₂.sub (memLp_const _)).const_mul _
  have hY₂ : MemLp Y 2 μ := (hv₂.sub (memLp_const _)).const_mul _
  have hQ₁ : MemLp Q₁ 2 μ := memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht z.re hz
  have hQ₂ : MemLp Q₂ 2 μ := memLp_deformedShiftSchurTraceResponseCentered_of_ne u hu i ht z'.re hz'
  have hd : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hInt {F H : UpperEntries n → ℂ} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
      Integrable (fun w => W w*(F w*H w)) μ :=
    (memLp_one_iff_integrable.1 (hF.fun_mul hH (r := 1))).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWC)
  have hA (w : UpperEntries n) : A w-(∫ q, A q ∂μ) = X w-d w+Q₁ w := by
    unfold A X d Q₁
    rw [deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t z.re hz,
      integral_deformedShiftSchurDenominator_eq_minorMean_nonreal u hu i ht hz,
      Complex.re_add_im]
    dsimp only [m,μ]
    ring
  have hB (w : UpperEntries n) : B w-(∫ q, B q ∂μ) = Y w+Q₂ w := by
    unfold B Y Q₂
    rw [integral_deformedShiftSchurTraceResponse_eq_minorSquareTrace u hu i ht hz']
    simp only [deformedShiftSchurTraceResponseCentered,v,μ,normalizedMinorResolventSquareTraceComplex,
      Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have hR (j k : J) : Measurable (fun w => R w j k) := by
    simp only [R,G,Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      (measurable_minorResolvent_apply i j l z'.re hz').mul (measurable_minorResolvent_apply i l k z'.re hz')
  have hQ₂row (w : UpperEntries n) : realRowQuadraticForm (R (zeroSites w {i})) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ) : ℂ)*(R (zeroSites w {i})).trace = Q₂ w := by
    have he : (fun j : J => symmetricFill w i j) = fun j : J => symmetricFill w j i := by
      funext j
      simp only [symmetricFill,min_comm,max_comm]
    rw [he]
    simp only [Q₂,R,G,minorResolvent_zeroSites_singleton,deformedShiftSchurTraceResponseCentered,
      deformedShiftSchurTraceResponse_eq_realRowQuadraticForm_of_ne _ i z'.re hz']
    rfl
  have hZero₁ : (∫ w, W w*(X w*Q₂ w) ∂μ) = 0 := by
    have h := integral_mul_gaussianMinorRowCentered_eq_zero u hu i ht R hR (fun w => T w*X w) (hT.mul hX)
    dsimp only at h
    simp only [hQ₂row,hXMask,mul_assoc] at h
    exact h (hInt hX₂ hQ₂)
  have hZero₂ : (∫ w, W w*(Q₁ w*Y w) ∂μ) = 0 := by
    have h := integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ z.re z.im hz
      (fun w => T w*Y w) (hT.mul hY)
    simp only [hYMask,mul_assoc] at h
    have he : (∫ w, W w*(Y w*Q₁ w) ∂μ) = 0 := h (hInt hY₂ hQ₁)
    simpa only [mul_comm (Y _) (Q₁ _)] using he
  let P (q : (J → ℝ) × UpperEntries n) := T q.2*(Y q.2+
    (realRowQuadraticForm (R q.2) q.1-((t/(n : ℝ) : ℝ) : ℂ)*(R q.2).trace))
  have hP : Measurable P := (hT.comp measurable_snd).mul ((hY.comp measurable_snd).add
    (measurable_centeredGaussianRowForm (Ω := (J → ℝ) × UpperEntries n)
      (fun q => R q.2) Prod.fst (t/(n : ℝ)) (fun j k => (hR j k).comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp measurable_fst)))
  have hPull (w : UpperEntries n) : P ((cavitySplit i w).1,zeroSites w {i}) = W w*(Y w+Q₂ w) := by
    change T (zeroSites w {i})*(Y (zeroSites w {i})+
      (realRowQuadraticForm (R (zeroSites w {i})) (fun j => symmetricFill w i j)-
        ((t/(n : ℝ) : ℝ) : ℂ)*(R (zeroSites w {i})).trace)) = _
    rw [hQ₂row,hYMask]
  have hZero₃ : (∫ w, W w*(d w*(Y w+Q₂ w)) ∂μ) = 0 := by
    have hI : Integrable (fun w => W w*(Y w+Q₂ w)) μ :=
      ((hY₂.add hQ₂).integrable (by norm_num)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWC)
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht P hP 1
    dsimp only at h
    simp only [hPull,pow_one,integral_gaussianDiagonalVariance_coordinate,mul_zero] at h
    have hProd : Integrable (fun w => (W w*(Y w+Q₂ w))*d w) μ := by
      simpa only [mul_assoc,Pi.add_apply] using hInt (hY₂.add hQ₂) hd
    have he : (∫ w, (W w*(Y w+Q₂ w))*d w ∂μ) = 0 := h hI hProd
    simpa only [mul_assoc,mul_comm (Y _+Q₂ _) (d _)] using he
  let U₁ (w : UpperEntries n) := W w*(Q₁ w*Q₂ w)
  let U₂ (w : UpperEntries n) := W w*(X w*Y w)
  let U₃ (w : UpperEntries n) := W w*(X w*Q₂ w)
  let U₄ (w : UpperEntries n) := W w*(Q₁ w*Y w)
  let U₅ (w : UpperEntries n) := W w*(d w*(Y w+Q₂ w))
  have hI₁ : Integrable U₁ μ := hInt hQ₁ hQ₂
  have hI₂ : Integrable U₂ μ := hInt hX₂ hY₂
  have hI₃ : Integrable U₃ μ := hInt hX₂ hQ₂
  have hI₄ : Integrable U₄ μ := hInt hQ₁ hY₂
  have hI₅ : Integrable U₅ μ := hInt hd (hY₂.add hQ₂)
  have hEq : (fun w => W w*((A w-(∫ q, A q ∂μ))*(B w-(∫ q, B q ∂μ)))) = U₁+U₂+U₃+U₄-U₅ := by
    funext w
    simp only [hA,hB,U₁,U₂,U₃,U₄,U₅,Pi.add_apply,Pi.sub_apply]
    ring
  rw [hEq,integral_sub' (((hI₁.add hI₂).add hI₃).add hI₄) hI₅,
    integral_add' ((hI₁.add hI₂).add hI₃) hI₄,integral_add' (hI₁.add hI₂) hI₃,
    integral_add' hI₁ hI₂]
  simp only [U₁,U₃,U₄,U₅,hZero₁,hZero₂,hZero₃,add_zero,sub_zero]
  have hMain (w : UpperEntries n) : U₂ w = (t : ℂ)^2*(W w*((m w-(∫ q, m q ∂μ))*(v w-(∫ q, v q ∂μ)))) := by
    dsimp only [U₂,X,Y]
    ring
  simp_rw [hMain,integral_const_mul]

end LevyProbe
