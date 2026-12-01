module

public import Gaussian.DeformedShiftT2NearAxisTrace

/-! The true truncated inner covariance is exactly the centered
near-axis deletion observation under the original sample weight. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem integral_deformedShiftT2_nearAxis_covariance_eq_centered_trace
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (i : Fin n) {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {f χ : ℝ → ℝ} (hd : Measurable (deriv (deriv f))) (hD : Integrable (deriv (deriv f)))
    {ell : ℝ} (hEll : 0 ≤ ell)
    (hFlat : ∀ y, |y| ≤ ell → χ y=1 ∧ deriv χ y=0) :
    let b := deformedShiftT2NearAxisTrace i (deriv (deriv f)) ell
    (∫ p in deformedShiftT2NearAxis ell, helfferDbarTwice f χ p.1 p.2*
        deformedShiftComplexDeletionCovariance μ i W ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) =
      ∫ w, W w*(b w-(∫ v, b v ∂μ)) ∂μ := by
  intro b
  let S := deformedShiftT2NearAxis ell
  let d := deriv (deriv f)
  let J := deformedShiftT2NearAxisIntegrand i d
  let C (w : UpperEntries n) := W w-(∫ v, W v ∂μ)
  let ν := (volume : Measure (ℝ × ℝ)).restrict S
  let A (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hS : MeasurableSet S := measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
  have hC : Measurable C := hW.sub_const _
  have hCI : Integrable C μ := hWI.sub (integrable_const _)
  have hE := integrableOn_deformedShiftT2NearAxis_envelope hD ell
  have hM : Measurable (fun p : UpperEntries n × (ℝ × ℝ) => C p.1*J p.1 p.2) :=
    (hC.comp measurable_fst).mul (measurable_uncurry_deformedShiftT2NearAxisIntegrand i hd)
  have hI : Integrable (fun p : UpperEntries n × (ℝ × ℝ) => C p.1*J p.1 p.2) (μ.prod ν) := by
    apply (hCI.norm.mul_prod hE).mono' hM.aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_deformedShiftT2NearAxisIntegrand_le i d p.1 p.2) (norm_nonneg _)
  have hInner (p : ℝ × ℝ) (hp : p ∈ S) :
      A p*deformedShiftComplexDeletionCovariance μ i W (z p) = ∫ w, C w*J w p ∂μ := by
    obtain ⟨hχ,hχ'⟩ := hFlat p.2 hp
    have hA : A p=Complex.I*(p.2:ℂ)*(d p.1:ℂ) := by
      simp [A,helfferDbarTwice,hχ,hχ',d]
    by_cases hη : p.2=0
    · simp [hA,hη,J,deformedShiftT2NearAxisIntegrand]
    have hz : (z p).im ≠ 0 := by simpa [z,Complex.mul_im] using hη
    let D := deformedShiftDeletionTrace i (z p)
    have hDI : Integrable D μ := (integrable_const (2/|(z p).im| : ℝ)).mono'
      (measurable_deformedShiftDeletionTrace i hz).aestronglyMeasurable
      (ae_of_all _ (norm_deformedShiftDeletionTrace_le i hz))
    have hWDI : Integrable (fun w => W w*D w) μ :=
      hWI.mul_bdd (measurable_deformedShiftDeletionTrace i hz).aestronglyMeasurable
        (ae_of_all _ (norm_deformedShiftDeletionTrace_le i hz))
    change A p*(∫ w, W w*(D w-(∫ v, D v ∂μ)) ∂μ) = _
    rw [integral_mul_sub_mean_eq_sub_mean_mul hWI hDI hWDI,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    change A p*(C w*D w) = C w*J w p
    rw [hA]
    unfold J deformedShiftT2NearAxisIntegrand D z
    ring
  let M := 4*ell*(∫ x, |d x|)
  have hB (w : UpperEntries n) : ‖b w‖ ≤ M := norm_deformedShiftT2NearAxisTrace_le i hd hD hEll w
  have hBm : Measurable b := measurable_deformedShiftT2NearAxisTrace i hd ell
  have hBI : Integrable b μ := (integrable_const M).mono' hBm.aestronglyMeasurable (ae_of_all _ hB)
  have hWBI : Integrable (fun w => W w*b w) μ := hWI.mul_bdd hBm.aestronglyMeasurable (ae_of_all _ hB)
  change (∫ p in S, A p*deformedShiftComplexDeletionCovariance μ i W (z p)) = _
  calc
    _ = ∫ p, (∫ w, C w*J w p ∂μ) ∂ν := setIntegral_congr_fun hS hInner
    _ = ∫ w, (∫ p, C w*J w p ∂ν) ∂μ := (integral_integral_swap hI).symm
    _ = ∫ w, C w*b w ∂μ := by simp_rw [integral_const_mul]; rfl
    _ = _ := (integral_mul_sub_mean_eq_sub_mean_mul hWI hBI hWBI).symm

end LevyProbe
