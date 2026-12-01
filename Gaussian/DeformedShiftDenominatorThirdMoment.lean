module

public import Gaussian.DeformedShiftDenominatorSecondMoment
public import Gaussian.DeformedShiftSchurHigherIntegrability
public import Gaussian.DeformedShiftDiagonalCubic
public import Gaussian.SchurWickCubicConditioning
import Gaussian.WeakDiagonalPoint

/-! Exact signed cube in the true Gaussian Schur denominator, keeping
both the diagonal variance and the conditional quadratic Wick term. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix ENNReal

namespace LevyProbe

/-- The complete conditional expansion of the signed centered Schur
cube under a measurable bounded minor test. -/
theorem integral_mul_cube_centered_deformedShiftSchurDenominator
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
    (∫ w, W w*(A w-(∫ v, A v ∂μ))^3 ∂μ) =
      (∫ w, W w*K w^3 ∂μ) + 3*Complex.ofReal (2*t/(n : ℝ))*(∫ w, W w*K w ∂μ) +
        6*(a : ℂ)^2*(∫ w, W w*K w*(G w*G w).trace ∂μ) +
        8*(a : ℂ)^3*(∫ w, W w*((G w)^3).trace ∂μ) := by
  intro μ a A m K G W
  let J := {j : Fin n // j ≠ i}
  let p (w : UpperEntries n) := zeroSites w {i}
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ E η
  let X (w : UpperEntries n) := K w+Q w
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  let _ : ENNReal.HolderTriple 3 3 (ENNReal.ofReal (3/2)) :=
    .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (3/2)) 3 1 :=
    .of_toReal (by norm_num [Real.holderTriple_iff])
  have hp : Measurable p := measurable_zeroSites {i}
  have hW : Measurable W := hT.comp hp
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ C := hC _
  have hWInt : Integrable W μ := (integrable_const C).mono' hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hG (j k : J) : Measurable (fun w => G w j k) := measurable_minorResolvent_apply i j k E hη.ne'
  have hGmask (w : UpperEntries n) : G (p w) = G w := minorResolvent_zeroSites_singleton w i E η
  have hGs (w : UpperEntries n) (j k : J) : G w j k = G w k j := by
    exact congrArg (fun M : Matrix J J ℂ => M k j) (transpose_minorResolvent_eq_self w i E hη)
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i E hη.ne'
  have hKm : Measurable K := (hm.sub_const _).const_mul _
  have hmMask (w : UpperEntries n) : m (p w) = m w := by
    change (G (p w)).trace/(n : ℂ) = (G w).trace/(n : ℂ)
    rw [hGmask]
  have hKmask (w : UpperEntries n) : K (p w) = K w := by simp only [K,hmMask]
  have hm₃ : MemLp m 3 μ := (memLp_const (η⁻¹ : ℝ)).of_le hm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_normalizedMinorResolventTrace_le_inv_height w i E η hη)
  have hK₃ : MemLp K 3 μ := (hm₃.sub (memLp_const _)).const_mul (t : ℂ)
  have hd₃ : MemLp d 3 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  have hzi : z.im = η := by simp [z,Complex.mul_im]
  have hzr : z.re = E := by simp [z,Complex.mul_re]
  have hQ₃ : MemLp Q 3 μ := by
    simpa only [Q,hzi,hzr,Nat.cast_ofNat] using memLp_gaussianSchurFluctuation_empty_nat_of_ne u hu i ht
      (z := z) (by rw [hzi]; exact hη.ne') (k := 3) (by decide)
  have hX₃ : MemLp X 3 μ := hK₃.add hQ₃
  have hInt {F H I : UpperEntries n → ℂ} (hF : MemLp F 3 μ) (hH : MemLp H 3 μ) (hI : MemLp I 3 μ) :
      Integrable (fun w => W w*(F w*H w*I w)) μ := by
    have hP := (hF.fun_mul hH (r := ENNReal.ofReal (3/2))).fun_mul hI (r := 1)
    exact (memLp_one_iff_integrable.1 hP).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hk₁ : Integrable (fun w => W w*K w) μ :=
    (hK₃.integrable (by norm_num)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hq₁ : Integrable (fun w => W w*Q w) μ :=
    (hQ₃.integrable (by norm_num)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hx₁ : Integrable (fun w => W w*X w) μ :=
    (hX₃.integrable (by norm_num)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hWb)
  have hx₂ : Integrable (fun w => W w*X w^2) μ := by
    simpa only [pow_two,mul_one] using hInt hX₃ hX₃ (memLp_const (1:ℂ))
  have hk₃ : Integrable (fun w => W w*K w^3) μ := by
    simpa only [pow_succ,pow_zero,one_mul] using hInt hK₃ hK₃ hK₃
  have hk₂q : Integrable (fun w => W w*K w^2*Q w) μ := by
    simpa only [pow_two,mul_assoc] using hInt hK₃ hK₃ hQ₃
  have hkq₂ : Integrable (fun w => W w*K w*Q w^2) μ := by
    simpa only [pow_two,mul_assoc] using hInt hK₃ hQ₃ hQ₃
  have hq₃ : Integrable (fun w => W w*Q w^3) μ := by
    simpa only [pow_succ,pow_zero,one_mul] using hInt hQ₃ hQ₃ hQ₃
  have hx₃ : Integrable (fun w => W w*X w^3) μ := by
    simpa only [pow_succ,pow_zero,one_mul] using hInt hX₃ hX₃ hX₃
  have hx₂d : Integrable (fun w => W w*X w^2*d w) μ := by
    simpa only [pow_two,mul_assoc] using hInt hX₃ hX₃ hd₃
  have hxd₂ : Integrable (fun w => W w*X w*d w^2) μ := by
    simpa only [pow_two,mul_assoc] using hInt hX₃ hd₃ hd₃
  have hdCub : Integrable (fun w => W w*d w^3) μ := by
    simpa only [pow_succ,pow_zero,one_mul] using hInt hd₃ hd₃ hd₃
  have hRowEq (w : UpperEntries n) :
      realRowQuadraticForm (G (p w)) (fun j => symmetricFill w i j)-(a : ℂ)*(G (p w)).trace = Q w := by
    rw [hGmask]
    simp only [G,Q,gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hη.ne',a]
  have hRowRaw (w : UpperEntries n) :
      realRowQuadraticForm (G w) (fun j => symmetricFill w i j)-
        (Complex.ofReal (t/(n : ℝ)))*(G w).trace = Q w := by
    have h := hRowEq w
    rw [hGmask] at h
    exact h
  have hQx : (∫ w, W w*Q w ∂μ) = 0 := by
    have h := integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ E η hη.ne' T hT
    exact h hq₁
  have hXx : (∫ w, W w*X w ∂μ) = ∫ w, W w*K w ∂μ := by
    simp only [X,mul_add]
    rw [integral_add hk₁ hq₁,hQx,add_zero]
  have hKQx : (∫ w, W w*K w^2*Q w ∂μ) = 0 := by
    have h := integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ E η hη.ne'
      (fun w => T w*K w^2) (hT.mul (hKm.pow_const 2))
    have hKmask' := hKmask
    simp only [p] at hKmask'
    simp only [hKmask'] at h
    exact h hk₂q
  have hQsq : (∫ w, W w*K w*Q w^2 ∂μ) =
      2*(a : ℂ)^2*(∫ w, W w*K w*(G w*G w).trace ∂μ) := by
    have h := integral_mul_gaussianMinorRowCentered_product_eq_trace u hu i ht G G hG hG hGs hGs
      (fun w => T w*K w) (hT.mul hKm)
    dsimp only at h
    have hGmask' := hGmask
    have hKmask' := hKmask
    simp only [p] at hGmask' hKmask'
    simp only [hGmask',hKmask',hRowRaw] at h
    simpa only [pow_two,W,p] using h (by simpa only [pow_two,W,p] using hkq₂)
  have hQcube : (∫ w, W w*Q w^3 ∂μ) = 8*(a : ℂ)^3*(∫ w, W w*((G w)^3).trace ∂μ) := by
    have h := integral_mul_cube_gaussianMinorRowCentered_eq_trace u hu i ht G hG hGs T hT
    dsimp only at h
    have hGmask' := hGmask
    simp only [p] at hGmask'
    simp only [hGmask',hRowRaw] at h
    exact h hq₃
  let Y (x : (J → ℝ) × UpperEntries n) := K x.2+
    (realRowQuadraticForm (G x.2) x.1-(a : ℂ)*(G x.2).trace)
  have hY : Measurable Y := (hKm.comp measurable_snd).add
    (measurable_centeredGaussianRowForm (Ω := (J → ℝ) × UpperEntries n)
      (fun x => G x.2) Prod.fst a (fun j k => (hG j k).comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp measurable_fst))
  have hYpull (w : UpperEntries n) : Y ((cavitySplit i w).1,zeroSites w {i}) = X w := by
    change K (p w)+(realRowQuadraticForm (G (p w)) (fun j => symmetricFill w i j)-
      (a : ℂ)*(G (p w)).trace) = X w
    rw [hKmask]
    have hRowEq' := hRowEq w
    rw [hRowEq']
  have hx₂dZ : (∫ w, W w*X w^2*d w ∂μ) = 0 := by
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht
      (fun x => T x.2*(Y x)^2) ((hT.comp measurable_snd).mul (hY.pow_const 2)) 1
    dsimp only at h
    simp only [hYpull,pow_one,integral_gaussianDiagonalVariance_coordinate,mul_zero] at h
    exact h hx₂ hx₂d
  have hxd₂V : (∫ w, W w*X w*d w^2 ∂μ) =
      Complex.ofReal (2*t/(n : ℝ))*(∫ w, W w*K w ∂μ) := by
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht
      (fun x => T x.2*Y x) ((hT.comp measurable_snd).mul hY) 2
    dsimp only at h
    simp only [hYpull,integral_sq_gaussianDiagonalVariance_coordinate ht] at h
    rw [h hx₁ hxd₂,hXx,mul_comm]
  have hdZ : (∫ w, W w*d w^3 ∂μ) = 0 := by
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht (fun x => T x.2)
      (hT.comp measurable_snd) 3
    dsimp only at h
    simp only [integral_cube_gaussianDiagonalVariance_coordinate,mul_zero] at h
    exact h hWInt hdCub
  have hA (w : UpperEntries n) : A w-(∫ v, A v ∂μ) = X w-d w := by
    rw [show A w-(∫ v, A v ∂μ) = K w-d w+Q w from
      centered_deformedShiftSchurDenominator_eq u w hu i ht E hη]
    unfold X
    ring
  have hExp : (∫ w, W w*(A w-(∫ v, A v ∂μ))^3 ∂μ) =
      (∫ w, W w*X w^3 ∂μ)+3*(Complex.ofReal (2*t/(n : ℝ))*(∫ w, W w*K w ∂μ)) :=
    calc
      _ = ∫ w, W w*X w^3-3*(W w*X w^2*d w)+3*(W w*X w*d w^2)-W w*d w^3 ∂μ := by
        apply integral_congr_ae
        filter_upwards with w
        rw [hA]
        ring
      _ = (∫ w, W w*X w^3 ∂μ)+3*(Complex.ofReal (2*t/(n : ℝ))*(∫ w, W w*K w ∂μ)) := by
        have h₁ : Integrable (fun w => W w*X w^3-3*(W w*X w^2*d w)) μ :=
          hx₃.sub (hx₂d.const_mul 3)
        have h₂ : Integrable (fun w => W w*X w^3-3*(W w*X w^2*d w)+3*(W w*X w*d w^2)) μ :=
          h₁.add (hxd₂.const_mul 3)
        rw [integral_sub h₂ hdCub,integral_add h₁ (hxd₂.const_mul 3),
          integral_sub hx₃ (hx₂d.const_mul 3),integral_const_mul,integral_const_mul,hx₂dZ,hxd₂V,hdZ]
        ring
  have hCube : (∫ w, W w*X w^3 ∂μ) =
      (∫ w, W w*K w^3 ∂μ)+6*(a : ℂ)^2*(∫ w, W w*K w*(G w*G w).trace ∂μ)+
        8*(a : ℂ)^3*(∫ w, W w*((G w)^3).trace ∂μ) := by
    calc
      _ = ∫ w, W w*K w^3+3*(W w*K w^2*Q w)+3*(W w*K w*Q w^2)+W w*Q w^3 ∂μ := by
        apply integral_congr_ae
        filter_upwards with w
        unfold X
        ring
      _ = _ := by
        have h₁ : Integrable (fun w => W w*K w^3+3*(W w*K w^2*Q w)) μ :=
          hk₃.add (hk₂q.const_mul 3)
        have h₂ : Integrable (fun w => W w*K w^3+3*(W w*K w^2*Q w)+3*(W w*K w*Q w^2)) μ :=
          h₁.add (hkq₂.const_mul 3)
        rw [integral_add h₂ hq₃,integral_add h₁ (hkq₂.const_mul 3),
          integral_add hk₃ (hk₂q.const_mul 3),integral_const_mul,integral_const_mul,hKQx,hQsq,hQcube]
        ring
  rw [hExp,hCube]
  ring

end LevyProbe
