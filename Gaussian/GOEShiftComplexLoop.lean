module

public import Gaussian.ShiftHolomorphicPole
public import Gaussian.GOEShiftVarianceMain
public import Gaussian.GOESpectralPhase

/-! The GOE resolvent covariance and its deterministic response are
holomorphic before the small-height cutoff. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff

namespace LevyProbe

/-- The weighted unnormalized resolvent trace as a function of one complex
spectral parameter. -/
def shiftComplexWeightedTrace {n : ℕ} (μ : Measure (UpperEntries n))
    (W : UpperEntries n → ℂ) (z : ℂ) : ℂ :=
  ∑ i : Fin n, shiftWeightedComplexPole μ (fun w => eigenvalue w i) W 1 z

theorem shiftComplexWeightedTrace_eq_integral_trace {n : ℕ}
    {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ] {W : UpperEntries n → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    shiftComplexWeightedTrace μ W ((E : ℂ) + (η : ℂ)*Complex.I) =
      ∫ w, W w * Matrix.trace (resolventMatrix w E η) ∂μ := by
  let z : ℂ := (E : ℂ) + (η : ℂ)*Complex.I
  have hz : z.im ≠ 0 := by simpa [z, Complex.mul_im] using hη
  unfold shiftComplexWeightedTrace shiftWeightedComplexPole
  rw [← integral_finsetSum _ (fun i _ =>
    integrable_shiftWeightedComplexPole_integrand (μ := μ) (measurable_eigenvalue i)
      hW hM hWM 1 hz)]
  apply integral_congr_ae
  filter_upwards with w
  rw [resolventMatrix_eq_realSymmetricSpectralMultiplier, trace_realSymmetricSpectralMultiplier,
    Finset.mul_sum]
  simp only [z, pow_one, sub_add_eq_sub_sub, helfferScalarResolvent]

theorem differentiableOn_shiftComplexWeightedTrace {n : ℕ}
    {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ] {W : UpperEntries n → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M) :
    DifferentiableOn ℂ (shiftComplexWeightedTrace μ W) {z : ℂ | z.im ≠ 0} := by
  unfold shiftComplexWeightedTrace
  apply DifferentiableOn.fun_sum
  intro i _
  exact differentiableOn_shiftWeightedComplexPole (measurable_eigenvalue i) hW hM hWM 1

/-- The centered GOE loop covariance in the complex spectral variable. -/
def shiftComplexResolventCovariance {n : ℕ} (μ : Measure (UpperEntries n))
    (W : UpperEntries n → ℂ) (z : ℂ) : ℂ :=
  shiftComplexWeightedTrace μ W z -
    (∫ w, W w ∂μ) * shiftComplexWeightedTrace μ (fun _ => 1) z

theorem shiftComplexResolventCovariance_eq_height {n : ℕ}
    {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ] {W : UpperEntries n → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M)
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    shiftComplexResolventCovariance μ W ((E : ℂ) + (η : ℂ)*Complex.I) =
      shiftResolventCovariance μ W E η := by
  rw [shiftComplexResolventCovariance, shiftComplexWeightedTrace_eq_integral_trace hW hM hWM E hη,
    shiftComplexWeightedTrace_eq_integral_trace measurable_const zero_le_one
      (fun _ => by simp : ∀ w : UpperEntries n, ‖(1 : ℂ)‖ ≤ 1) E hη]
  simp only [one_mul, shiftResolventCovariance]

theorem differentiableOn_shiftComplexResolventCovariance {n : ℕ}
    {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ] {W : UpperEntries n → ℂ}
    (hW : Measurable W) {M : ℝ} (hM : 0 ≤ M) (hWM : ∀ w, ‖W w‖ ≤ M) :
    DifferentiableOn ℂ (shiftComplexResolventCovariance μ W) {z : ℂ | z.im ≠ 0} := by
  unfold shiftComplexResolventCovariance
  exact (differentiableOn_shiftComplexWeightedTrace hW hM hWM).sub
    ((differentiableOn_shiftComplexWeightedTrace measurable_const
      zero_le_one (fun _ => by simp : ∀ w : UpperEntries n, ‖(1 : ℂ)‖ ≤ 1)).const_mul _)

/-- The deterministic holomorphic loop response before the scalar
characteristic prefactor is inserted. -/
def goeShiftComplexLoopResponse (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  shiftWeightedComplexPole goeSemicircleMeasure id (fun x => Complex.ofReal (deriv f x)) 1 z /
    (z + 2 * shiftWeightedComplexPole goeSemicircleMeasure id (fun _ => 1) 1 z)

theorem goeShiftComplexLoopResponse_eq_height (f : ℝ → ℝ) (E η : ℝ) :
    goeShiftComplexLoopResponse f ((E : ℂ) + (η : ℂ)*Complex.I) =
      goeSemicircleWeightedStieltjes f E η /
        ((E : ℂ) + (η : ℂ)*Complex.I + 2 * goeSemicircleStieltjes E η) := by
  have hQ : shiftWeightedComplexPole goeSemicircleMeasure id
      (fun x => Complex.ofReal (deriv f x)) 1 ((E : ℂ)+(η : ℂ)*Complex.I) =
      goeSemicircleWeightedStieltjes f E η := by
    unfold shiftWeightedComplexPole goeSemicircleWeightedStieltjes
    rw [integral_goeSemicircleMeasure]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Complex.real_smul, Complex.ofReal_mul, mul_assoc, id_eq, pow_one,
      sub_add_eq_sub_sub, helfferScalarResolvent]
  have hP : shiftWeightedComplexPole goeSemicircleMeasure id
      (fun _ => 1) 1 ((E : ℂ)+(η : ℂ)*Complex.I) =
      goeSemicircleStieltjes E η := by
    unfold shiftWeightedComplexPole goeSemicircleStieltjes
    rw [integral_goeSemicircleMeasure]
    simp only [Complex.real_smul, id_eq, pow_one, one_mul, sub_add_eq_sub_sub,
      helfferScalarResolvent]
  simp only [goeShiftComplexLoopResponse, hQ, hP]

theorem differentiableOn_goeShiftComplexLoopResponse {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {C : ℝ} (hC : ∀ x, |deriv f x| ≤ C) :
    DifferentiableOn ℂ (goeShiftComplexLoopResponse f) {z : ℂ | z.im ≠ 0} := by
  let S := {z : ℂ | z.im ≠ 0}
  let V (z : ℂ) := shiftWeightedComplexPole goeSemicircleMeasure id
    (fun x => Complex.ofReal (deriv f x)) 1 z
  let M (z : ℂ) := shiftWeightedComplexPole goeSemicircleMeasure id (fun _ => 1) 1 z
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hVD : DifferentiableOn ℂ V S :=
    differentiableOn_shiftWeightedComplexPole measurable_id
      (Complex.continuous_ofReal.comp hf.continuous_deriv_one).measurable hC₀
      (fun x => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hC x) 1
  have hMD : DifferentiableOn ℂ M S :=
    differentiableOn_shiftWeightedComplexPole measurable_id measurable_const zero_le_one
      (fun _ => by simp : ∀ x : ℝ, ‖(1 : ℂ)‖ ≤ 1) 1
  have hB (z : ℂ) (hz : z ∈ S) : z + 2*M z ≠ 0 := by
    have hz' : (z.re : ℂ) + (z.im : ℂ)*Complex.I = z := Complex.re_add_im z
    have hEq : M z = goeSemicircleStieltjes z.re z.im := by
      rw [← hz']
      unfold M shiftWeightedComplexPole goeSemicircleStieltjes
      rw [integral_goeSemicircleMeasure]
      simp only [Complex.real_smul, id_eq, pow_one, one_mul, sub_add_eq_sub_sub,
        helfferScalarResolvent, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, zero_sub, sub_zero, add_zero, zero_add, mul_one]
    rw [hEq]
    simpa only [hz'] using goeSemicircleStieltjes_slope_ne_zero z.re hz
  exact hVD.div (differentiableOn_id.add (hMD.const_mul _)) hB

/-- The characteristic covariance error before the height integration. -/
def goeShiftCharacteristicComplexResidual (n : ℕ) (f : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  let μ := goe n
  let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
  shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s) z -
    (2 * Complex.I * (s : ℂ) * ψ s) * goeShiftComplexLoopResponse f z

theorem goeShiftCharacteristicComplexResidual_eq_height
    (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (s E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    let μ := goe n
    let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
    goeShiftCharacteristicComplexResidual n f s ((E : ℂ)+(η : ℂ)*Complex.I) =
      shiftResolventCovariance μ (shiftSpectralPhase μ f s) E η -
        ((2 * Complex.I * (s : ℂ)) /
          ((E : ℂ)+(η : ℂ)*Complex.I+2*goeSemicircleStieltjes E η)) *
          ψ s * goeSemicircleWeightedStieltjes f E η := by
  intro μ ψ
  have hW := measurable_shiftSpectralPhase μ hf s
  have hWb (w : UpperEntries n) : ‖shiftSpectralPhase μ f s w‖ ≤ 1 :=
    (norm_shiftSpectralPhase μ f s w).le
  change shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s) ((E : ℂ)+(η : ℂ)*Complex.I) -
    (2*Complex.I*(s : ℂ)*ψ s) * goeShiftComplexLoopResponse f ((E : ℂ)+(η : ℂ)*Complex.I) = _
  rw [shiftComplexResolventCovariance_eq_height hW zero_le_one hWb E hη,
    goeShiftComplexLoopResponse_eq_height]
  dsimp only [μ, ψ]
  simp only [div_eq_mul_inv]
  ring

theorem differentiableOn_goeShiftCharacteristicComplexResidual
    (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} (hC : ∀ x, |deriv f x| ≤ C) (s : ℝ) :
    DifferentiableOn ℂ (goeShiftCharacteristicComplexResidual n f s) {z : ℂ | z.im ≠ 0} := by
  have hW := measurable_shiftSpectralPhase (goe n) hf.continuous.measurable s
  have hWb (w : UpperEntries n) : ‖shiftSpectralPhase (goe n) f s w‖ ≤ 1 :=
    (norm_shiftSpectralPhase (goe n) f s w).le
  exact (differentiableOn_shiftComplexResolventCovariance hW zero_le_one hWb).sub
    ((differentiableOn_goeShiftComplexLoopResponse hf hC).const_mul _)

end LevyProbe
