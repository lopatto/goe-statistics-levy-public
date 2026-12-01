module

public import Gaussian.DeformedShiftT1Expansion
public import Gaussian.DeformedShiftMinorPhase
public import Gaussian.ShiftCovarianceCentering
import Gaussian.GOEConditioning

/-! The actual T1 minor phase can be centered exactly before applying
the signed quadratic and cubic denominator estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The mean-zero native T1 tilt supported on the true deleted minor. -/
def deformedShiftT1Tilt {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ)
    (i : Fin n) (s : ℝ) (w : UpperEntries n) : ℂ :=
  shiftSpectralPhase (μ.map (zeroSites · {i})) f s w-
    ∫ v, deformedShiftMinorPhase μ f i s v ∂μ

theorem measurable_deformedShiftT1Tilt {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} (hf : Measurable f) (i : Fin n) (s : ℝ) :
    Measurable (deformedShiftT1Tilt μ f i s) :=
  (measurable_shiftSpectralPhase _ hf s).sub_const _

theorem integral_deformedShiftT1Tilt_zeroSites_eq_zero
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (i : Fin n) (s : ℝ) :
    (∫ w, deformedShiftT1Tilt μ f i s (zeroSites w {i}) ∂μ) = 0 := by
  let P := deformedShiftMinorPhase μ f i s
  have hP : Integrable P μ := (integrable_const (1:ℝ)).mono'
    (measurable_deformedShiftMinorPhase μ hf i s).aestronglyMeasurable
    (ae_of_all _ fun w => (norm_deformedShiftMinorPhase μ f i s w).le)
  change (∫ w, P w-(∫ v, P v ∂μ) ∂μ) = _
  rw [integral_sub hP (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

theorem norm_deformedShiftT1Tilt_le {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (w : UpperEntries n) :
    ‖deformedShiftT1Tilt μ f i s w‖ ≤ 2 := by
  have h := norm_integral_le_of_norm_le (μ := μ) (f := deformedShiftMinorPhase μ f i s)
    (integrable_const (1:ℝ)) (ae_of_all _ fun v => (norm_deformedShiftMinorPhase μ f i s v).le)
  rw [integral_const,probReal_univ,one_smul] at h
  unfold deformedShiftT1Tilt
  exact (norm_sub_le _ _).trans ((add_le_add (norm_shiftSpectralPhase _ f s w).le h).trans_eq (by norm_num))

/-- The source T1 is exactly its linear cavity covariance plus the signed
quadratic and reciprocal cubic errors against the centered minor tilt. -/
theorem integral_minorPhase_centered_diagonalResolvent_eq_native_T1
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k : Fin n, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i E η
    let a := ∫ w, A w ∂μ
    let G (w : UpperEntries n) := diagonalResolvent w i E η
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i E η
    let D (w : UpperEntries n) := A w-a
    let R (w : UpperEntries n) := D w^3/(a^3*A w)
    let P := deformedShiftMinorPhase μ f i s
    let W (w : UpperEntries n) := deformedShiftT1Tilt μ f i s (zeroSites w {i})
    (∫ w, P w*(G w-(∫ v, G v ∂μ)) ∂μ) =
      ((t : ℂ)/a^2)*(∫ w, P w*(m w-(∫ v, m v ∂μ)) ∂μ) -
        (∫ w, W w*D w^2 ∂μ)/a^3 + ∫ w, W w*R w ∂μ := by
  intro μ A a G m D R P W
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hP₀ : Measurable P := measurable_deformedShiftMinorPhase μ hf i s
  have hP₁ (w : UpperEntries n) : ‖P w‖ ≤ 1 := (norm_deformedShiftMinorPhase μ f i s w).le
  have hP : Integrable P μ := (integrable_const (1:ℝ)).mono' hP₀.aestronglyMeasurable (ae_of_all _ hP₁)
  have hW (w : UpperEntries n) : W w = P w-(∫ v, P v ∂μ) := rfl
  have hWI : Integrable W μ := hP.sub (integrable_const _)
  have hW₀ : (∫ w, W w ∂μ) = 0 := integral_deformedShiftT1Tilt_zeroSites_eq_zero hf i s
  have hG : Integrable G μ := (integrable_const η⁻¹).mono'
    (continuous_resolventEntry i i E η hη.ne').measurable.aestronglyMeasurable
    (ae_of_all _ fun w => norm_resolventEntry_le_inv_height w i i E hη)
  have hm : Integrable m μ := (integrable_const (η⁻¹:ℝ)).mono'
    (measurable_normalizedMinorResolventTrace i E hη.ne').aestronglyMeasurable
    (ae_of_all _ fun w => norm_normalizedMinorResolventTrace_le_inv_height w i E η hη)
  obtain ⟨hD₂,hR,_⟩ := ae_centered_diagonalResolvent_eq_schur_expansion u i t E hη
  have hNoCenter {X : UpperEntries n → ℂ} (hX : Integrable X μ) :
      (∫ w, W w*(X w-(∫ v, X v ∂μ)) ∂μ) = ∫ w, W w*X w ∂μ := by
    have hWX : Integrable (fun w => W w*X w) μ :=
      hX.bdd_mul (hP₀.sub_const _).aestronglyMeasurable
        (ae_of_all _ fun w => norm_deformedShiftT1Tilt_le f i s (zeroSites w {i}))
    simp_rw [mul_sub]
    rw [integral_sub hWX (hWI.mul_const _),integral_mul_const,hW₀,zero_mul,sub_zero]
  have hShift {X : UpperEntries n → ℂ} (hX : Integrable X μ) :
      (∫ w, W w*(X w-(∫ v, X v ∂μ)) ∂μ) = ∫ w, P w*(X w-(∫ v, X v ∂μ)) ∂μ := by
    have h := integral_mul_sub_mean_eq_sub_mean_mul hP hX
      (hX.bdd_mul hP₀.aestronglyMeasurable (ae_of_all _ hP₁))
    exact (hNoCenter hX).trans h.symm
  rw [← hShift hG]
  have h := integral_mul_centered_diagonalResolvent_eq_schur_expansion u hu i ht E hη
    (deformedShiftT1Tilt μ f i s) (measurable_deformedShiftT1Tilt μ hf i s) (norm_deformedShiftT1Tilt_le f i s)
  change (∫ w, W w*(G w-(∫ v, G v ∂μ)) ∂μ) = _ at h
  rw [h,hShift hm,hNoCenter hD₂,hNoCenter hR]

end LevyProbe
