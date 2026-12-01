module

public import Gaussian.DeformedShiftHolomorphicStability
public import Gaussian.GOEShiftComplexLoop
public import Gaussian.DeformedShiftLoopStability
import Gaussian.GOEConditioning

/-! The actual T2 phase insertion and the Schur loop residual are
holomorphic on any rectangle where the expected stability stays nonzero. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The exact finite sum of site covariances of the actual phase
replacement, viewed as a function of the spectral variable. -/
def deformedShiftT2PhaseCovarianceComplex {n : ℕ} (μ : Measure (UpperEntries n))
    (f : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  ∑ i : Fin n, shiftDiagonalResolventCovarianceComplex μ i
    (shiftSpectralPhase μ f s-deformedShiftMinorPhase μ f i s) z

theorem differentiableOn_deformedShiftT2PhaseCovarianceComplex {n : ℕ}
    (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    DifferentiableOn ℂ (deformedShiftT2PhaseCovarianceComplex μ f s) {z : ℂ | z.im ≠ 0} := by
  unfold deformedShiftT2PhaseCovarianceComplex
  apply DifferentiableOn.fun_sum
  intro i _
  have hW := measurable_shiftSpectralPhase μ hf s
  have hP := measurable_deformedShiftMinorPhase μ hf i s
  have h₁ : Integrable (shiftSpectralPhase μ f s) μ :=
    (integrable_const (1:ℝ)).mono' hW.aestronglyMeasurable
      (ae_of_all _ fun w => (norm_shiftSpectralPhase μ f s w).le)
  have h₂ : Integrable (deformedShiftMinorPhase μ f i s) μ :=
    (integrable_const (1:ℝ)).mono' hP.aestronglyMeasurable
      (ae_of_all _ fun w => (norm_deformedShiftMinorPhase μ f i s w).le)
  exact differentiableOn_shiftDiagonalResolventCovarianceComplex i (hW.sub hP) (h₁.sub h₂)

/-- The exact T2 term uses the same order of scalar multiplication as
the underlying real-height shift identity. -/
theorem deformedShiftT2PhaseCovarianceComplex_eq_height {n : ℕ}
    (μ : Measure (UpperEntries n)) (f : ℝ → ℝ) (s E η : ℝ) :
    deformedShiftT2PhaseCovarianceComplex μ f s ((E : ℂ)+(η : ℂ)*Complex.I) =
      ∑ i : Fin n, ∫ w,
        (diagonalResolvent w i E η-(∫ v, diagonalResolvent v i E η ∂μ))*
          (shiftSpectralPhase μ f s w-deformedShiftMinorPhase μ f i s w) ∂μ := by
  unfold deformedShiftT2PhaseCovarianceComplex shiftDiagonalResolventCovarianceComplex
  simp only [diagonalResolventComplex,Pi.sub_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    zero_sub,neg_zero,add_zero,zero_add,mul_comm]

/-- The nonvanishing native stability condition is open on the
nonreal plane, so each stable compact rectangle has a holomorphic neighborhood. -/
theorem isOpen_deformedShiftSchurStability_nonzero {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    IsOpen {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0} := by
  have hS : IsOpen {z : ℂ | z.im ≠ 0} :=
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hQ := (differentiableOn_deformedShiftExpectedSchurResponse u hu ht).continuousOn
  exact (continuousOn_const.sub hQ).isOpen_inter_preimage hS isOpen_compl_singleton

/-- Holomorphy of the actual solved T1 residual is local to the region
where its expected inverse-square stability denominator is nonzero. -/
theorem differentiableOn_deformedShift_T1_solvedResidual {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    let μ := gaussianFrom u t
    let Q := deformedShiftExpectedSchurResponse u t
    let Z := shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s)
    let T₂ := deformedShiftT2PhaseCovarianceComplex μ f s
    DifferentiableOn ℂ (fun z => Z z-T₂ z/(1-Q z))
      {z : ℂ | z.im ≠ 0 ∧ 1-Q z ≠ 0} := by
  intro μ Q Z T₂
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let S := {z : ℂ | z.im ≠ 0 ∧ 1-Q z ≠ 0}
  have hSub : S ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz => hz.1
  have hZ := differentiableOn_shiftComplexResolventCovariance (μ := μ)
    (measurable_shiftSpectralPhase μ hf s) zero_le_one
    (fun w => (norm_shiftSpectralPhase μ f s w).le)
  have hQ := (differentiableOn_deformedShiftExpectedSchurResponse u hu ht).mono hSub
  have hT := (differentiableOn_deformedShiftT2PhaseCovarianceComplex μ hf s).mono hSub
  have h₁ : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) S := differentiableOn_const _
  exact (hZ.mono hSub).sub (hT.div (h₁.sub hQ) fun _ hz => hz.2)

end LevyProbe
