module

public import Gaussian.DeformedShiftVarianceContourAreaSpatialCutoff
public import Gaussian.DeformedShiftVarianceContourKernelReflection
public import Gaussian.DeformedShiftDeletionReflection

/-! Simultaneous height reflection makes the full retained covariance
real. Its normalization is exactly the physical compact variance. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate NNReal

namespace LevyProbe

theorem ofReal_re_deformedShiftVarianceContourAreaPair_retained
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    (f g : ℝ → ℝ) {χ : ℝ → ℝ} (hχ : Function.Even χ) {ε : ℝ} (hε : 0 < ε) :
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    let I := deformedShiftVarianceContourAreaPair f g χ S S (deformedShiftVarianceContourActual u t)
    (I.re:ℂ) = I := by
  intro S I
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  let A (f : ℝ → ℝ) (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let W (p q : ℝ × ℝ) := A f p*A g q*deformedShiftVarianceContourActual u t (z p) (z q)
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable
  have heS : e ⁻¹' S = S := by
    ext p
    change (ε ≤ |-p.2|) ↔ (ε ≤ |p.2|)
    rw [abs_neg]
  have he : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have he' : MeasurePreserving e (volume.restrict S) (volume.restrict S) := by
    simpa only [heS] using he.restrict_preimage hS
  have hChange (J : ℝ × ℝ → ℂ) : (∫ p in S, J (e p)) = ∫ p in S, J p :=
    he'.integral_comp e.measurableEmbedding J
  have hZ (p : ℝ × ℝ) : z (e p) = conj (z p) := by
    change (p.1:ℂ)+Complex.ofReal (-p.2)*Complex.I = conj ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
    simp only [Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have hnZ (p : ℝ × ℝ) (hp : p ∈ S) : (z p).im ≠ 0 := by
    simpa only [z,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
      Complex.I_re,Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add] using abs_pos.mp (hε.trans_le hp)
  have hRef (p q : ℝ × ℝ) (hp : p ∈ S) (hq : q ∈ S) :
      W (e p) (e q) = conj (W p q) := by
    have hA (f : ℝ → ℝ) (v : ℝ × ℝ) : A f (e v) = conj (A f v) :=
      helfferDbarTwice_conj_height (f:=f) hχ v.1 v.2
    simp only [W,hA,hZ,deformedShiftVarianceContourActual_conj hn u ht (hnZ p hp) (hnZ q hq),map_mul]
  have hConj : conj I = I := by
    change conj (∫ p in S, ∫ q in S, W p q) = ∫ p in S, ∫ q in S, W p q
    calc
      _ = ∫ p in S, ∫ q in S, conj (W p q) := by simp_rw [integral_conj]
      _ = ∫ p in S, ∫ q in S, W (e p) (e q) := by
        apply setIntegral_congr_fun hS
        intro p hp
        apply setIntegral_congr_fun hS
        intro q hq
        exact (hRef p q hp hq).symm
      _ = _ := by
        simp_rw [show ∀ p : ℝ × ℝ, (∫ q in S, W (e p) (e q)) = ∫ q in S, W (e p) q from
          fun p => hChange (W (e p))]
        exact hChange (fun p => ∫ q in S, W p q)
  have him := congrArg Complex.im hConj
  rw [Complex.conj_im] at him
  apply Complex.ext
  · exact Complex.ofReal_re I.re
  · rw [Complex.ofReal_im]
    linarith only [him]

theorem deformedShiftVarianceContourAreaPair_retained_actual_eq_deriv
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    (f g χ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    deformedShiftVarianceContourAreaPair f g χ S S (deformedShiftVarianceContourActual u t) =
      deformedShiftVarianceContourAreaPair f g χ S S
        (fun z w => deriv (deformedShiftVarianceContourPrimitive u t z) w) := by
  intro S
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable
  have hIm (p : ℝ × ℝ) (hp : p ∈ S) : ((p.1:ℂ)+(p.2:ℂ)*Complex.I).im ≠ 0 := by
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
      Complex.I_re,Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add] using abs_pos.mp (hε.trans_le hp)
  unfold deformedShiftVarianceContourAreaPair
  apply setIntegral_congr_fun hS
  intro p hp
  apply setIntegral_congr_fun hS
  intro q hq
  simp only [deformedShiftVarianceContourActual_eq_deriv hn u ht (hIm p hp) (hIm q hq)]

theorem ofReal_deformedShiftVarianceContourVariance_growing_eq_full_area_deriv
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    (time density cutoff : ℝ≥0) (r : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 (deformedShiftGrowingRawHeatProfileTest time density cutoff r R)) :
    let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
    let χ := scaledShiftCutoff R
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    (deformedShiftVarianceContourVariance u t f χ (-(3*R)) (3*R) ε (2*R):ℂ) =
      ((1/(2*Real.pi^2):ℝ):ℂ) *
        deformedShiftVarianceContourAreaPair f f χ S S
          (fun z w => deriv (deformedShiftVarianceContourPrimitive u t z) w) := by
  intro f χ S
  rw [deformedShiftVarianceContourVariance_growing_eq_full_area hn u ht time density cutoff r hR hε hf,
    Complex.ofReal_mul]
  rw [ofReal_re_deformedShiftVarianceContourAreaPair_retained hn u ht f f (even_scaledShiftCutoff R) hε,
    deformedShiftVarianceContourAreaPair_retained_actual_eq_deriv hn u ht f f χ hε]

end LevyProbe
