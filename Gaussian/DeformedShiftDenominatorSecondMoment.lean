module

public import Gaussian.DeformedShiftDenominatorMean
public import Gaussian.DeformedShiftDiagonalMoments
public import Gaussian.DeformedShiftSchurQuadratic
public import Gaussian.SchurWickBilinearConditioning

/-! Conditional second moment of the true centered Schur denominator in LSY v4 (6.58)–(6.59). -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace LevyProbe

/-- The exact nonconjugated second denominator moment against a bounded
minor-measurable test. In the centered phase application the constant
Gaussian diagonal term cancels. -/
theorem integral_mul_sq_centered_deformedShiftSchurDenominator
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let a := t/(n : ℝ)
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i E η
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i E η
    let K (w : UpperEntries n) := (t : ℂ)*(m w-(∫ v, m v ∂μ))
    let G (w : UpperEntries n) := minorResolvent w i E η
    let W (w : UpperEntries n) := T (zeroSites w {i})
    (∫ w, W w*(A w-(∫ v, A v ∂μ))^2 ∂μ) =
      (∫ w, W w*K w^2 ∂μ) + ((2*t/(n : ℝ) : ℝ) : ℂ)*(∫ w, W w ∂μ) +
        2*(a : ℂ)^2*(∫ w, W w*(G w*G w).trace ∂μ) := by
  intro μ a A m K G W
  let J := {j : Fin n // j ≠ i}
  let p (w : UpperEntries n) := zeroSites w {i}
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ E η
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hp : Measurable p := measurable_zeroSites {i}
  have hW : Measurable W := hT.comp hp
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ C := hC _
  have hWInt : Integrable W μ := (integrable_const C).mono' hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hG (j k : J) : Measurable (fun w => G w j k) := measurable_minorResolvent_apply i j k E hη.ne'
  have hGmask (w : UpperEntries n) : G (p w) = G w := minorResolvent_zeroSites_singleton w i E η
  have hGs (w : UpperEntries n) (j k : J) : G w j k = G w k j := by
    exact congrArg (fun M : Matrix J J ℂ => M k j) (transpose_minorResolvent_eq_self w i E hη)
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i E hη.ne'
  have hKmeas : Measurable K := (hm.sub_const _).const_mul _
  have hmMask (w : UpperEntries n) : m (p w) = m w := by
    change (G (p w)).trace/(n : ℂ) = (G w).trace/(n : ℂ)
    rw [hGmask]
  have hKmask (w : UpperEntries n) : K (p w) = K w := by
    simp only [K,hmMask]
  have hm₂ : MemLp m 2 μ := (memLp_const (η⁻¹ : ℝ)).of_le hm.aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
      exact norm_normalizedMinorResolventTrace_le_inv_height w i E η hη)
  have hK₂ : MemLp K 2 μ := (hm₂.sub (memLp_const _)).const_mul _
  have hD₂ : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hQ₂ : MemLp Q 2 μ := memLp_gaussianSchurFluctuation u t i ∅ E η hη
  have hInt {F H : UpperEntries n → ℂ} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
      Integrable (fun w => W w*(F w*H w)) μ :=
    (memLp_one_iff_integrable.1 (hF.fun_mul hH (r := 1))).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hI₁ : Integrable (fun w => W w*K w^2) μ := by simpa only [pow_two] using hInt hK₂ hK₂
  have hI₂ : Integrable (fun w => W w*d w^2) μ := by simpa only [pow_two] using hInt hD₂ hD₂
  have hI₃ : Integrable (fun w => W w*Q w^2) μ := by simpa only [pow_two] using hInt hQ₂ hQ₂
  have hI₄ : Integrable (fun w => W w*(K w*Q w)) μ := hInt hK₂ hQ₂
  have hI₅ : Integrable (fun w => W w*((K w+Q w)*d w)) μ := hInt (hK₂.add hQ₂) hD₂
  have hA (w : UpperEntries n) : A w-(∫ v, A v ∂μ) = K w-d w+Q w :=
    centered_deformedShiftSchurDenominator_eq u w hu i ht E hη
  have hRowEq (w : UpperEntries n) :
      realRowQuadraticForm (G (p w)) (fun j => symmetricFill w i j)-(a : ℂ)*(G (p w)).trace = Q w := by
    rw [hGmask]
    simp only [G,Q,gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hη.ne',a]
  have hQTerm : (∫ w, W w*Q w^2 ∂μ) = 2*(a : ℂ)^2*∫ w, W w*(G w*G w).trace ∂μ := by
    have h := integral_mul_gaussianMinorRowCentered_product_eq_trace u hu i ht G G hG hG hGs hGs T hT
    dsimp only at h
    have hRowEq' := hRowEq
    have hGmask' := hGmask
    simp only [p,a] at hRowEq' hGmask'
    simp only [hRowEq'] at h
    simp only [hGmask'] at h
    simpa only [pow_two] using h (by simpa only [pow_two] using hI₃)
  have hQD : (∫ w, W w*d w^2 ∂μ) = ((2*t/(n : ℝ) : ℝ) : ℂ)*(∫ w, W w ∂μ) := by
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht (fun x => T x.2)
      (hT.comp measurable_snd) 2 hWInt hI₂
    dsimp only at h
    rw [integral_sq_gaussianDiagonalVariance_coordinate ht] at h
    exact h.trans (mul_comm _ _)
  have hKQ : (∫ w, W w*(K w*Q w) ∂μ) = 0 := by
    have h := integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ E η hη.ne'
      (fun w => T w*K w) (hT.mul hKmeas)
    have hKmask' := hKmask
    simp only [p] at hKmask'
    simp only [hKmask',mul_assoc] at h
    exact h hI₄
  let F (x : (J → ℝ) × UpperEntries n) := T x.2 *
    (K x.2 + (realRowQuadraticForm (G x.2) x.1-(a : ℂ)*(G x.2).trace))
  have hF : Measurable F := (hT.comp measurable_snd).mul ((hKmeas.comp measurable_snd).add
    (measurable_centeredGaussianRowForm (Ω := (J → ℝ) × UpperEntries n)
      (fun x => G x.2) Prod.fst a (fun j k => (hG j k).comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp measurable_fst)))
  have hFpull (w : UpperEntries n) : F ((cavitySplit i w).1,p w) = W w*(K w+Q w) := by
    change T (p w)*(K (p w)+(realRowQuadraticForm (G (p w)) (fun j => symmetricFill w i j)-
      (a : ℂ)*(G (p w)).trace)) = _
    rw [hKmask,hRowEq]
  have hFD : (∫ w, W w*((K w+Q w)*d w) ∂μ) = 0 := by
    have hFInt : Integrable (fun w => W w*(K w+Q w)) μ :=
      ((hK₂.add hQ₂).integrable (by norm_num)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht F hF 1
    dsimp only at h
    simp only [p] at hFpull
    simp only [hFpull,pow_one,integral_gaussianDiagonalVariance_coordinate,mul_zero] at h
    simpa only [mul_assoc] using h hFInt (by simpa only [mul_assoc] using hI₅)
  let U₁ (w : UpperEntries n) := W w*K w^2
  let U₂ (w : UpperEntries n) := W w*d w^2
  let U₃ (w : UpperEntries n) := W w*Q w^2
  let U₄ (w : UpperEntries n) := 2*(W w*(K w*Q w))
  let U₅ (w : UpperEntries n) := 2*(W w*((K w+Q w)*d w))
  have hU₄ : Integrable U₄ μ := hI₄.const_mul _
  have hU₅ : Integrable U₅ μ := hI₅.const_mul _
  have hWExp : (fun w => W w*(A w-(∫ v, A v ∂μ))^2) = U₁+U₂+U₃+U₄-U₅ := by
    funext w
    simp only [hA,U₁,U₂,U₃,U₄,U₅,Pi.add_apply,Pi.sub_apply]
    ring
  rw [hWExp,integral_sub' (((hI₁.add hI₂).add hI₃).add hU₄) hU₅,
    integral_add' ((hI₁.add hI₂).add hI₃) hU₄,integral_add' (hI₁.add hI₂) hI₃,integral_add' hI₁ hI₂]
  simp only [U₄,U₅,integral_const_mul,hQTerm,hQD,hKQ,hFD,mul_zero,add_zero,sub_zero]

end LevyProbe
