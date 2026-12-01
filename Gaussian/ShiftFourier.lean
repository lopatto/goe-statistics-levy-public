module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian averaging and the compact inverse multiplier in the reverse heat step of LSY v4,
§7.1.4. The Fourier convention here is the Mathlib convention with frequency `2 * π * ξ`. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff FourierTransform NNReal SchwartzMap

namespace LevyProbe

/-- The phase for the inverse Fourier transform in the translation variable. -/
def shiftFourierPhase (ξ s : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * ξ * s) : ℂ) * Complex.I)

@[simp] theorem norm_shiftFourierPhase (ξ s : ℝ) : ‖shiftFourierPhase ξ s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_shiftFourierPhase : Continuous fun p : ℝ × ℝ => shiftFourierPhase p.1 p.2 := by
  unfold shiftFourierPhase
  fun_prop

private theorem shiftFourierPhase_add (ξ s t : ℝ) :
    shiftFourierPhase ξ (s + t) = shiftFourierPhase ξ s * shiftFourierPhase ξ t := by
  unfold shiftFourierPhase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- Inverse Fourier integral for the first coordinate after passing to relative coordinates. -/
def shiftFourierEval (q : ℝ → ℂ) (s : ℝ) : ℂ := ∫ ξ, shiftFourierPhase ξ s * q ξ

theorem shiftFourierEval_eq_fourierInv (q : ℝ → ℂ) : shiftFourierEval q = 𝓕⁻ q := by
  funext s
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  simp [shiftFourierEval, shiftFourierPhase]

/-- Averaging an inverse Fourier representation against an integrable weight multiplies
its spectral amplitude by the transform of that weight. `a = 1` is the sign for averaging
by an independent shift and `a = -1` is the convolution sign. -/
theorem shiftFourierEval_integral_mul_add {μ : Measure ℝ} [SFinite μ]
    {q K : ℝ → ℂ} (hq : Integrable q) (hK : Integrable K μ) (a s : ℝ) :
    (∫ y, K y * shiftFourierEval q (s + a * y) ∂μ) =
      shiftFourierEval (fun ξ => q ξ * ∫ y, shiftFourierPhase ξ (a * y) * K y ∂μ) s := by
  let g (y ξ : ℝ) : ℂ := K y * q ξ * shiftFourierPhase ξ (s + a * y)
  have hg : Integrable (Function.uncurry g) (μ.prod volume) := by
    have hp : Continuous fun p : ℝ × ℝ => shiftFourierPhase p.2 (s + a * p.1) :=
      continuous_shiftFourierPhase.comp
        (show Continuous (fun p : ℝ × ℝ => (p.2, s + a * p.1)) by fun_prop)
    refine (hK.norm.mul_prod hq.norm).mono'
      ((hK.mul_prod hq).aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
    refine ae_of_all _ fun p => ?_
    change ‖K p.1 * q p.2 * shiftFourierPhase p.2 (s + a * p.1)‖ ≤ ‖K p.1‖ * ‖q p.2‖
    simp only [norm_mul, norm_shiftFourierPhase, mul_one, le_rfl]
  calc
    _ = ∫ y, ∫ ξ, g y ξ ∂volume ∂μ := by
      congr 1
      funext y
      rw [shiftFourierEval, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by dsimp [g]; ring
    _ = ∫ ξ, ∫ y, g y ξ ∂μ := integral_integral_swap hg
    _ = _ := by
      unfold shiftFourierEval
      apply integral_congr_ae
      refine ae_of_all _ fun ξ => ?_
      change (∫ y, g y ξ ∂μ) = shiftFourierPhase ξ s *
        (q ξ * ∫ y, shiftFourierPhase ξ (a * y) * K y ∂μ)
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      simp only [g, shiftFourierPhase_add]
      ring

/-- `universalityperturbation2`: averaging over an independent real shift introduces its
characteristic function evaluated at the corresponding angular frequency. -/
theorem shiftFourierEval_integral_shift {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ → ℂ}
    (hq : Integrable q) (s : ℝ) :
    (∫ y, shiftFourierEval q (s + y) ∂μ) =
      shiftFourierEval (fun ξ => q ξ * charFun μ (2 * Real.pi * ξ)) s := by
  simpa only [one_mul, mul_one, charFun_apply_real, shiftFourierPhase, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using
    (shiftFourierEval_integral_mul_add hq (integrable_const (1 : ℂ)) 1 s :
      (∫ y, (1 : ℂ) * shiftFourierEval q (s + 1 * y) ∂μ) = _)

/-- Convolution by an integrable spatial kernel multiplies a Fourier amplitude by the
forward Fourier transform of that kernel. -/
theorem shiftFourierEval_convolution {q K : ℝ → ℂ} (hq : Integrable q) (hK : Integrable K)
    (s : ℝ) :
    (∫ y, K y * shiftFourierEval q (s - y)) = shiftFourierEval (fun ξ => q ξ * 𝓕 K ξ) s := by
  rw [show (fun y => K y * shiftFourierEval q (s - y)) =
      (fun y => K y * shiftFourierEval q (s + (-1) * y)) by simp [sub_eq_add_neg]]
  rw [shiftFourierEval_integral_mul_add hq hK]
  congr 1
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change shiftFourierPhase ξ (-1 * y) * K y =
    Complex.exp ((↑(-2 * Real.pi * y * ξ) : ℂ) * Complex.I) • K y
  unfold shiftFourierPhase
  rw [smul_eq_mul]
  congr 1
  push_cast
  ring_nf

/-- The exponent of the Gaussian frequency damping for variance `v`. -/
def shiftGaussianExponent (v : ℝ≥0) (ξ : ℝ) : ℝ := 2 * Real.pi ^ 2 * v * ξ ^ 2

/-- `universalityperturbation2`: averaging the inverse Fourier test over a Gaussian shift
translates by its mean and damps the amplitude by the exact half-variance at angular frequency. -/
theorem shiftFourierEval_integral_gaussian (v : ℝ≥0) (b : ℝ) {q : ℝ → ℂ}
    (hq : Integrable q) (s : ℝ) :
    (∫ y, shiftFourierEval q (s + y) ∂gaussianReal b v) =
      shiftFourierEval (fun ξ => q ξ * ↑(Real.exp (-shiftGaussianExponent v ξ))) (s + b) := by
  rw [shiftFourierEval_integral_shift hq]
  unfold shiftFourierEval
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  have hChar : charFun (gaussianReal b v) (2 * Real.pi * ξ) =
      shiftFourierPhase ξ b * ↑(Real.exp (-shiftGaussianExponent v ξ)) := by
    rw [charFun_gaussianReal, shiftFourierPhase, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    unfold shiftGaussianExponent
    push_cast
    ring
  change shiftFourierPhase ξ s * (q ξ * charFun (gaussianReal b v) (2 * Real.pi * ξ)) =
    shiftFourierPhase ξ (s + b) * (q ξ * ↑(Real.exp (-shiftGaussianExponent v ξ)))
  rw [hChar, shiftFourierPhase_add]
  ring

/-- The compact Fourier multiplier reversing centered Gaussian convolution. In the angular
frequency of LSY this is `κ(λ) exp(v λ² / 2)`, with `v` the variance. -/
def shiftInverseHeatMultiplier (v : ℝ≥0) (κ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  κ ξ * ↑(Real.exp (shiftGaussianExponent v ξ))

/-- Spatial kernel of the compact inverse Gaussian multiplier. -/
def shiftInverseHeatKernel (v : ℝ≥0) (κ : ℝ → ℂ) : ℝ → ℂ :=
  𝓕⁻ (shiftInverseHeatMultiplier v κ)

private theorem hasCompactSupport_shiftInverseHeatMultiplier (v : ℝ≥0) {κ : ℝ → ℂ}
    (hκ : HasCompactSupport κ) : HasCompactSupport (shiftInverseHeatMultiplier v κ) :=
  hκ.mul_right

private theorem contDiff_shiftInverseHeatMultiplier (v : ℝ≥0) {κ : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (shiftInverseHeatMultiplier v κ) := by
  unfold shiftInverseHeatMultiplier shiftGaussianExponent
  apply hκ.mul
  exact Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun ξ : ℝ => Real.exp (2 * Real.pi ^ 2 * v * ξ ^ 2)) by fun_prop)

/-- `universalityperturbation2`: a smooth compact cutoff makes the inverse heat kernel
integrable, even though the full reverse heat multiplier grows with frequency. -/
theorem exists_schwartz_shiftInverseHeatKernel (v : ℝ≥0) {κ : ℝ → ℂ}
    (hκ : HasCompactSupport κ) (hSmooth : ContDiff ℝ ∞ κ) :
    ∃ K : 𝓢(ℝ, ℂ), (K : ℝ → ℂ) = shiftInverseHeatKernel v κ := by
  let M := (hasCompactSupport_shiftInverseHeatMultiplier v hκ).toSchwartzMap
    (contDiff_shiftInverseHeatMultiplier v hSmooth)
  exact ⟨(𝓕⁻ M : 𝓢(ℝ, ℂ)), SchwartzMap.fourierInv_coe M⟩

/-- The spatial kernel of the compact inverse multiplier is integrable. -/
theorem integrable_shiftInverseHeatKernel (v : ℝ≥0) {κ : ℝ → ℂ}
    (hκ : HasCompactSupport κ) (hSmooth : ContDiff ℝ ∞ κ) :
    Integrable (shiftInverseHeatKernel v κ) := by
  obtain ⟨K, hK⟩ := exists_schwartz_shiftInverseHeatKernel v hκ hSmooth
  rw [← hK]
  exact K.integrable

/-- `universalityperturbation2`: the compact multiplier recovers an inverse Fourier test
exactly from its Gaussian averages. It is enough for the cutoff to equal one on the
frequency support of the test, up to a null set. -/
theorem shiftFourierEval_inverse_gaussian (v : ℝ≥0) (b : ℝ) {q κ : ℝ → ℂ}
    (hq : Integrable q) (hκ : HasCompactSupport κ) (hSmooth : ContDiff ℝ ∞ κ)
    (hCut : ∀ᵐ ξ ∂volume, q ξ = 0 ∨ κ ξ = 1) (s : ℝ) :
    (∫ y, shiftInverseHeatKernel v κ y *
      (∫ z, shiftFourierEval q (s - b - y + z) ∂gaussianReal b v)) = shiftFourierEval q s := by
  have hK := integrable_shiftInverseHeatKernel v hκ hSmooth
  have hDamp : Integrable fun ξ => q ξ * ↑(Real.exp (-shiftGaussianExponent v ξ)) := by
    have hc : Continuous fun ξ => (↑(Real.exp (-shiftGaussianExponent v ξ)) : ℂ) := by
      unfold shiftGaussianExponent
      fun_prop
    refine hq.norm.mono' (hq.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    refine ae_of_all _ fun ξ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
      unfold shiftGaussianExponent
      positivity)))
  have hRecover : 𝓕 (shiftInverseHeatKernel v κ) = shiftInverseHeatMultiplier v κ := by
    let M := (hasCompactSupport_shiftInverseHeatMultiplier v hκ).toSchwartzMap
      (contDiff_shiftInverseHeatMultiplier v hSmooth)
    have h := congrArg (fun S : 𝓢(ℝ, ℂ) => (S : ℝ → ℂ)) (FourierTransform.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)) M)
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe] at h
    exact h
  simp_rw [shiftFourierEval_integral_gaussian v b hq, show ∀ y : ℝ, s - b - y + b = s - y by
    intro y; ring, shiftFourierEval_convolution hDamp hK, hRecover]
  unfold shiftFourierEval
  apply integral_congr_ae
  filter_upwards [hCut] with ξ hξ
  rcases hξ with hZero | hOne
  · simp [hZero]
  unfold shiftInverseHeatMultiplier
  rw [hOne, one_mul, mul_assoc (q ξ), ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, mul_one]

/-- The difference of two translates of a Fourier test has the same frequency support. -/
theorem shiftFourierEval_translate_sub {q : ℝ → ℂ} (hq : Integrable q) (s h : ℝ) :
    shiftFourierEval q (s + h) - shiftFourierEval q s =
      shiftFourierEval (fun ξ => q ξ * (shiftFourierPhase ξ h - 1)) s := by
  have hIntegrable (t : ℝ) : Integrable (fun ξ => shiftFourierPhase ξ t * q ξ) := by
    have hPhase := continuous_shiftFourierPhase.comp
      (show Continuous (fun ξ : ℝ => (ξ, t)) by fun_prop)
    refine hq.norm.mono' (hPhase.aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
    exact ae_of_all _ fun ξ => by simp only [norm_mul, norm_shiftFourierPhase, one_mul, le_rfl]
  unfold shiftFourierEval
  rw [← integral_sub (hIntegrable _) (hIntegrable _)]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  simp only [shiftFourierPhase_add]
  ring

end LevyProbe
