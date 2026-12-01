module

public import Gaussian.DeformedShiftT1CovarianceError
import Local.BulkSpectralVariation
import Gaussian.GOEStart

/-! Summing the native site errors gives the exact coefficient that
multiplies the true full resolvent covariance in the LSY loop. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- The covariance of the unnormalized trace is the normalized
centered trace covariance multiplied by the number of sites. -/
theorem shiftResolventCovariance_eq_mul_normalizedTrace
    {n : ℕ} (hn : 0 < n) {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {W : UpperEntries n → ℂ} (hW : Integrable W μ)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    let m (w : UpperEntries n) := traceResolvent w E η
    shiftResolventCovariance μ W E η =
      (n : ℂ)*(∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ) := by
  intro m
  let M (w : UpperEntries n) := (resolventMatrix w E η).trace
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm : Measurable m := (continuous_traceResolvent E η hη.ne').measurable
  have hmcap (w : UpperEntries n) : ‖m w‖ ≤ η⁻¹ :=
    norm_traceResolvent_le_inv_height hn w E η hη
  have hmI : Integrable m μ :=
    (integrable_const (η⁻¹:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ hmcap)
  have hWm : Integrable (fun w => W w*m w) μ := hW.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hmcap)
  have hM (w : UpperEntries n) : M w = (n : ℂ)*m w := by
    change M w = (n : ℂ)*(M w/(n : ℂ))
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hN]
  change (∫ w, W w*M w ∂μ)-(∫ w, W w ∂μ)*(∫ w, M w ∂μ) = _
  simp_rw [hM,mul_left_comm (W _) (n : ℂ),integral_const_mul,mul_sub]
  rw [integral_sub hWm (hW.mul_const _),integral_mul_const]
  ring

/-- After summing the actual T1 site errors, the full covariance is
solved against the expected reciprocal-square stability factor. -/
theorem norm_shiftResolventCovariance_sub_T2_div_stability_le
    {n : ℕ} (hn : 0 < n) {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (s E : ℝ) {η : ℝ} (hη : 0 < η)
    (v : Fin n → ℂ) (r : Fin n → ℝ) {b : ℝ} (hb : 0 < b) :
    let m (w : UpperEntries n) := traceResolvent w E η
    let D (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i E η-
      (∫ y, diagonalResolvent y i E η ∂μ)
    let W := shiftSpectralPhase μ f s
    let P (i : Fin n) := deformedShiftMinorPhase μ f i s
    let Z := shiftResolventCovariance μ W E η
    let Q := (n : ℂ)⁻¹*∑ i, v i
    let T₂ := ∑ i, ∫ w, D i w*(W w-P i w) ∂μ
    (∀ i : Fin n, ‖(∫ w, P i w*D i w ∂μ)-
      v i*(∫ w, W w*(m w-(∫ y, m y ∂μ)) ∂μ)‖ ≤ r i) →
    b ≤ ‖1-Q‖ → ‖Z-T₂/(1-Q)‖ ≤ (∑ i, r i)/b := by
  intro m D W P Z Q T₂ hSite hbQ
  let X := ∫ w, W w*(m w-(∫ y, m y ∂μ)) ∂μ
  let R (i : Fin n) := (∫ w, P i w*D i w ∂μ)-v i*X
  have hW : Integrable W μ := (integrable_const (1:ℝ)).mono'
    (measurable_shiftSpectralPhase μ hf s).aestronglyMeasurable
    (ae_of_all _ fun w => (norm_shiftSpectralPhase μ f s w).le)
  have hZ : Z = (n : ℂ)*X := shiftResolventCovariance_eq_mul_normalizedTrace hn hW E hη
  have hSplit :
      Z = (∑ i, ∫ w, P i w*D i w ∂μ)+T₂ := by
    have h := shiftResolventCovariance_eq_minor_phase_split (μ := μ) hf s E hη
    change Z = (∑ i, ∫ w, D i w*P i w ∂μ)+T₂ at h
    simpa only [mul_comm (D _ _) (P _ _)] using h
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hQ : Q*Z = ∑ i, v i*X := by
    rw [hZ,← Finset.sum_mul]
    unfold Q
    field_simp [hN]
  have hR : (1-Q)*Z-T₂ = ∑ i, R i := by
    unfold R
    rw [Finset.sum_sub_distrib,← hQ]
    rw [show (∑ i, ∫ w, P i w*D i w ∂μ) = Z-T₂ by rw [hSplit]; ring]
    ring
  have hErr : ‖(1-Q)*Z-T₂‖ ≤ ∑ i, r i := by
    rw [hR]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hSite i)
  have hQ₀ : 0 < ‖1-Q‖ := hb.trans_le hbQ
  rw [show Z-T₂/(1-Q) = ((1-Q)*Z-T₂)/(1-Q) by
    field_simp [norm_pos_iff.mp hQ₀]]
  rw [norm_div]
  have hTot : 0 ≤ ∑ i, r i := (norm_nonneg _).trans hErr
  exact (div_le_div_of_nonneg_right hErr hQ₀.le).trans
    (div_le_div_of_nonneg_left hTot hb hbQ)

end LevyProbe
