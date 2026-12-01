module

public import Gaussian.DeformedShiftCrossCentering
public import Gaussian.DeformedShiftSchurCrossMoment
import Gaussian.GOEConditioning

/-! The actual nonconjugated covariance of the two centered Schur
denominators retains the real diagonal Gaussian variance. -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace LevyProbe

/-- The two denominator row quadratics contract to the physical
nonconjugated minor product trace, on any two nonreal heights. -/
theorem integral_mul_gaussianSchurFluctuation_cross_eq_minorTrace
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let G (v : ℂ) (w : UpperEntries n) := minorResolvent w i v.re v.im
    let Q (v : ℂ) (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ v.re v.im
    (∫ w, W w*(Q z w*Q q w) ∂μ) =
      2*((t/(n : ℝ) : ℝ) : ℂ)^2*(∫ w, W w*(G z w*G q w).trace ∂μ) := by
  intro μ W G Q
  let J := {j : Fin n // j ≠ i}
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hW : Measurable W := hT.comp (measurable_zeroSites {i})
  have hI : Integrable (fun w => W w*(Q z w*Q q w)) μ :=
    (memLp_one_iff_integrable.1 ((memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht z.re hz).fun_mul
      (memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht q.re hq) (r := 1))).bdd_mul
      hW.aestronglyMeasurable (ae_of_all _ fun w => hC (zeroSites w {i}))
  have hM (v : ℂ) (hv : v.im ≠ 0) (j k : J) : Measurable (fun w => G v w j k) :=
    measurable_minorResolvent_apply i j k v.re hv
  have hSymm (v : ℂ) (hv : v.im ≠ 0) (w : UpperEntries n) (j k : J) : G v w j k = G v w k j :=
    congrArg (fun M : Matrix J J ℂ => M k j) (transpose_minorResolvent_eq_self_of_ne w i v.re hv)
  have hMask (v : ℂ) (w : UpperEntries n) : G v (zeroSites w {i}) = G v w :=
    minorResolvent_zeroSites_singleton w i v.re v.im
  have hRow (v : ℂ) (hv : v.im ≠ 0) (w : UpperEntries n) :
      realRowQuadraticForm (G v (zeroSites w {i})) (fun j => symmetricFill w i j)-
        ((t/(n : ℝ) : ℝ) : ℂ)*(G v (zeroSites w {i})).trace = Q v w := by
    rw [hMask]
    simp only [G,Q,gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hv]
  have h := integral_mul_gaussianMinorRowCentered_product_eq_trace u hu i ht (G z) (G q)
    (hM z hz) (hM q hq) (hSymm z hz) (hSymm q hq) T hT
  dsimp only at h
  simp only [hRow z hz,hRow q hq] at h
  simp only [hMask] at h
  exact h hI

/-- The exact product of two *ensemble-centered* denominators contains
three terms: centered cavity means, the real diagonal variance, and the
nonconjugated Gaussian row contraction. -/
theorem integral_mul_centered_deformedShiftSchurDenominator_cross_eq
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z q : ℂ} (hz : z.im ≠ 0) (hq : q.im ≠ 0)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C) :
    let μ := gaussianFrom u t
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let A (v : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i v.re v.im
    let m (v : ℂ) (w : UpperEntries n) := normalizedMinorResolventTrace w i v.re v.im
    let G (v : ℂ) (w : UpperEntries n) := minorResolvent w i v.re v.im
    (∫ w, W w*((A z w-(∫ y, A z y ∂μ))*(A q w-(∫ y, A q y ∂μ))) ∂μ) =
      (t : ℂ)^2*(∫ w, W w*((m z w-(∫ y, m z y ∂μ))*(m q w-(∫ y, m q y ∂μ))) ∂μ)+
      ((2*t/(n : ℝ) : ℝ) : ℂ)*(∫ w, W w ∂μ)+
      2*((t/(n : ℝ) : ℝ) : ℂ)^2*(∫ w, W w*(G z w*G q w).trace ∂μ) := by
  intro μ W A m G
  let J := {j : Fin n // j ≠ i}
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let X (v : ℂ) (w : UpperEntries n) := (t : ℂ)*(m v w-(∫ y, m v y ∂μ))
  let Q (v : ℂ) (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ v.re v.im
  let Y (v : ℂ) (w : UpperEntries n) := X v w+Q v w
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hWm : Measurable W := hT.comp (measurable_zeroSites {i})
  have hW (w : UpperEntries n) : ‖W w‖ ≤ C := hC (zeroSites w {i})
  have hWI : Integrable W μ := (integrable_const C).mono' hWm.aestronglyMeasurable (ae_of_all _ hW)
  have hm (v : ℂ) (hv : v.im ≠ 0) : Measurable (m v) := measurable_normalizedMinorResolventTrace i v.re hv
  have hXm (v : ℂ) (hv : v.im ≠ 0) : Measurable (X v) := ((hm v hv).sub_const _).const_mul _
  have hXmask (v : ℂ) (w : UpperEntries n) : X v (zeroSites w {i}) = X v w := by
    simp only [X,m,normalizedMinorResolventTrace,minorResolvent_zeroSites_singleton]
  have hX₂ (v : ℂ) (hv : v.im ≠ 0) : MemLp (X v) 2 μ := by
    have hm₂ : MemLp (m v) 2 μ := (memLp_const (|v.im|⁻¹ : ℝ)).of_le (hm v hv).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_normalizedMinorResolventTrace_le_inv_abs_height w i v.re hv)
    exact (hm₂.sub (memLp_const _)).const_mul _
  have hQ₂ (v : ℂ) (hv : v.im ≠ 0) : MemLp (Q v) 2 μ :=
    memLp_gaussianSchurFluctuation_empty_of_ne u hu i ht v.re hv
  have hd₂ : MemLp d 2 μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hInt {F H : UpperEntries n → ℂ} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
      Integrable (fun w => W w*(F w*H w)) μ :=
    (memLp_one_iff_integrable.1 (hF.fun_mul hH (r := 1))).bdd_mul hWm.aestronglyMeasurable (ae_of_all _ hW)
  have hA (v : ℂ) (hv : v.im ≠ 0) (w : UpperEntries n) :
      A v w-(∫ y, A v y ∂μ) = Y v w-d w := by
    unfold A Y X d Q
    rw [deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t v.re hv,
      integral_deformedShiftSchurDenominator_eq_minorMean_nonreal u hu i ht hv,Complex.re_add_im]
    dsimp only [m,μ]
    ring
  have hZero (v q : ℂ) (hv : v.im ≠ 0) (hq : q.im ≠ 0) :
      (∫ w, W w*(X v w*Q q w) ∂μ) = 0 := by
    have h := integral_mul_gaussianSchurFluctuation_eq_zero u hu ht i ∅ q.re q.im hq
      (fun w => T w*X v w) (hT.mul (hXm v hv))
    simpa only [W,Q,hXmask,mul_assoc] using h (by
      simpa only [W,Q,hXmask,mul_assoc] using hInt (hX₂ v hv) (hQ₂ q hq))
  let R (v : ℂ) (p : (J → ℝ) × UpperEntries n) : ℂ :=
    realRowQuadraticForm (G v p.2) p.1-((t/(n : ℝ) : ℝ) : ℂ)*(G v p.2).trace
  let U (v : ℂ) (p : (J → ℝ) × UpperEntries n) := X v p.2+R v p
  let P (p : (J → ℝ) × UpperEntries n) := T p.2*(U z p+U q p)
  have hUM (v : ℂ) (hv : v.im ≠ 0) : Measurable (U v) :=
    ((hXm v hv).comp measurable_snd).add (measurable_centeredGaussianRowForm
      (fun p : (J → ℝ) × UpperEntries n => G v p.2) Prod.fst (t/(n : ℝ))
      (fun j k => (measurable_minorResolvent_apply i j k v.re hv).comp measurable_snd)
      (fun j => (measurable_pi_apply j).comp measurable_fst))
  have hPull (v : ℂ) (hv : v.im ≠ 0) (w : UpperEntries n) :
      U v ((cavitySplit i w).1,zeroSites w {i}) = Y v w := by
    change X v (zeroSites w {i}) +
      (realRowQuadraticForm (G v (zeroSites w {i})) (fun j => symmetricFill w i j)-
        ((t/(n : ℝ) : ℝ) : ℂ)*(G v (zeroSites w {i})).trace) = X v w+Q v w
    rw [hXmask]
    simp only [G,Q,minorResolvent_zeroSites_singleton,
      gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hv]
  have hD₀ : (∫ w, W w*((Y z w+Y q w)*d w) ∂μ) = 0 := by
    have h₂ : MemLp (fun w => Y z w+Y q w) 2 μ :=
      ((hX₂ z hz).add (hQ₂ z hz)).add ((hX₂ q hq).add (hQ₂ q hq))
    have hI : Integrable (fun w => W w*(Y z w+Y q w)) μ :=
      (h₂.integrable (by norm_num)).bdd_mul hWm.aestronglyMeasurable (ae_of_all _ hW)
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht P
      ((hT.comp measurable_snd).mul ((hUM z hz).add (hUM q hq))) 1
    dsimp only at h
    simp only [P,hPull z hz,hPull q hq,pow_one,integral_gaussianDiagonalVariance_coordinate,mul_zero] at h
    have hTerms : Integrable (fun w => (W w*(Y z w+Y q w))*d w) μ := by
      simpa only [mul_assoc] using hInt h₂ hd₂
    simpa only [W,d,mul_assoc] using h hI hTerms
  have hD₂ : (∫ w, W w*d w^2 ∂μ) = ((2*t/(n : ℝ) : ℝ) : ℂ)*(∫ w, W w ∂μ) := by
    have h := integral_mul_pow_gaussianDiagonalIncrement_row_minor u hu i ht
      (fun p => T p.2) (hT.comp measurable_snd) 2
    dsimp only at h
    rw [integral_sq_gaussianDiagonalVariance_coordinate ht] at h
    rw [mul_comm (((2*t/(n : ℝ) : ℝ) : ℂ))]
    exact h hWI (by simpa only [pow_two] using hInt hd₂ hd₂)
  let F₁ (w : UpperEntries n) := W w*(X z w*X q w)
  let F₂ (w : UpperEntries n) := W w*(Q z w*Q q w)
  let F₃ (w : UpperEntries n) := W w*(X z w*Q q w)
  let F₄ (w : UpperEntries n) := W w*(X q w*Q z w)
  let F₅ (w : UpperEntries n) := W w*((Y z w+Y q w)*d w)
  let F₆ (w : UpperEntries n) := W w*d w^2
  have hI₁ : Integrable F₁ μ := hInt (hX₂ z hz) (hX₂ q hq)
  have hI₂ : Integrable F₂ μ := hInt (hQ₂ z hz) (hQ₂ q hq)
  have hI₃ : Integrable F₃ μ := hInt (hX₂ z hz) (hQ₂ q hq)
  have hI₄ : Integrable F₄ μ := hInt (hX₂ q hq) (hQ₂ z hz)
  have hI₅ : Integrable F₅ μ := hInt
    (((hX₂ z hz).add (hQ₂ z hz)).add ((hX₂ q hq).add (hQ₂ q hq))) hd₂
  have hI₆ : Integrable F₆ μ := by simpa only [F₆,pow_two] using hInt hd₂ hd₂
  have hEq : (fun w => W w*((A z w-(∫ y, A z y ∂μ))*(A q w-(∫ y, A q y ∂μ)))) =
      F₁+F₂+F₃+F₄-F₅+F₆ := by
    funext w
    simp only [hA z hz,hA q hq,Y,F₁,F₂,F₃,F₄,F₅,F₆,Pi.add_apply,Pi.sub_apply]
    ring
  rw [hEq,integral_add' ((((hI₁.add hI₂).add hI₃).add hI₄).sub hI₅) hI₆,
    integral_sub' (((hI₁.add hI₂).add hI₃).add hI₄) hI₅,integral_add' ((hI₁.add hI₂).add hI₃) hI₄,
    integral_add' (hI₁.add hI₂) hI₃,integral_add' hI₁ hI₂]
  simp only [F₃,F₄,F₅,F₆,hZero z q hz hq,hZero q z hq hz,hD₀,hD₂,add_zero,sub_zero]
  have hF₁ (w : UpperEntries n) : F₁ w = (t : ℂ)^2*(W w*
      ((m z w-(∫ y, m z y ∂μ))*(m q w-(∫ y, m q y ∂μ)))) := by
    unfold F₁ X
    ring
  have hWick := integral_mul_gaussianSchurFluctuation_cross_eq_minorTrace u hu i ht hz hq T hT hC
  simp_rw [hF₁,integral_const_mul]
  rw [show (∫ w, F₂ w ∂μ) = _ from hWick]
  ring

end LevyProbe
