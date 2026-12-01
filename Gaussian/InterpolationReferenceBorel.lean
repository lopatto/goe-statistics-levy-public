module

public import Gaussian.AffinePhysicalTraceModulus
public import Gaussian.InterpolationReferenceTransport
public import Gaussian.SpectralVectorContinuity

/-! Borel trace events of the actual retained interpolation start and ordered endpoint. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace LevyProbe

/-- Changing the retained initial particles changes the mixed transform
continuously, including its exact normalized exterior atom contribution. -/
theorem norm_interpolationReference_freeStieltjes_sub_le_retained_poles
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (v w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : 0 < z.im) :
    ‖freeSpectralMeasureStieltjes (interpolationReferenceMeasure p lo hi ψ v) t z-
      freeSpectralMeasureStieltjes (interpolationReferenceMeasure p lo hi ψ w) t z‖ ≤ ‖v-w‖/z.im^2 := by
  let μ := interpolationBaseLabelMeasure p lo hi
  let φ := interpolationExtendedPath lo hi ψ v
  let χ := interpolationExtendedPath lo hi ψ w
  let d := fun x => χ x-φ x
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  have hφ : Measurable φ := measurable_interpolationExtendedPath lo hi hψ v
  have hχ : Measurable χ := measurable_interpolationExtendedPath lo hi hψ w
  have hD (x : ℝ) : |d x| ≤ ‖v-w‖ := by
    unfold d χ φ interpolationExtendedPath
    split_ifs with hx hi'
    · simpa only [sub_self,abs_zero] using norm_nonneg (v-w)
    · rw [abs_sub_comm,← Real.norm_eq_abs]
      exact norm_le_pi_norm (f := v-w) ⟨⌊x⌋₊,hi'⟩
    · simpa only [sub_self,abs_zero] using norm_nonneg (v-w)
  have h0 : affineSpectralPosition φ d 0 = φ := by
    funext x
    simp only [affineSpectralPosition,zero_mul,add_zero]
  have h1 : affineSpectralPosition φ d 1 = χ := by
    funext x
    simp only [affineSpectralPosition,d,one_mul,add_sub_cancel]
  have hBound := norm_affineFreeSpectralMeasureStieltjes_sub_le_of_time_le μ hφ (hχ.sub hφ)
    (norm_nonneg (v-w)) (ae_of_all _ hD) hz (a := 0) (b := 1) ht (s := t) (t := t) le_rfl
  change ‖freeSpectralMeasureStieltjes (μ.map (affineSpectralPosition φ d 0)) t z-
    freeSpectralMeasureStieltjes (μ.map (affineSpectralPosition φ d 1)) t z‖ ≤ _ at hBound
  rw [h0,h1] at hBound
  rw [show μ.map φ = interpolationReferenceMeasure p lo hi ψ v from
    map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hψ v,
    show μ.map χ = interpolationReferenceMeasure p lo hi ψ w from
      map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hψ w] at hBound
  simpa only [sub_self,zero_div,zero_sub,abs_neg,abs_one,mul_one,zero_add] using hBound

/-- A positive-height mixed transform is continuous in the actual initial vector. -/
theorem continuous_interpolationReference_freeStieltjes_retained_poles
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun d : Fin n → ℝ => freeSpectralMeasureStieltjes
      (interpolationReferenceMeasure p lo hi ψ d) t z) := by
  let K : ℝ≥0 := ⟨(z.im^2)⁻¹,by positivity⟩
  apply LipschitzWith.continuous (K := K)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm]
  change _ ≤ (z.im^2)⁻¹*‖u-v‖
  simpa only [div_eq_mul_inv,mul_comm] using
    norm_interpolationReference_freeStieltjes_sub_le_retained_poles hp₀ hp₁ h hψ u v ht hz

/-- The strict trace-deviation event is open in the pair of initial and
terminal ranks, even when it is tested at every energy and height in a rectangle. -/
theorem isOpen_interpolationReference_traceDeviationPairs
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {t : ℝ} (ht : 0 ≤ t)
    (J I : Set ℝ) (hη : ∀ η ∈ I, 0 < η) (R : ℝ → ℝ) :
    IsOpen {v : (Fin n → ℝ) × (Fin n → ℝ) | ∃ E ∈ J, ∃ η ∈ I,
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      R η < ‖stieltjesVector v.2 z-
        freeSpectralMeasureStieltjes (interpolationReferenceMeasure p lo hi ψ v.1) t z‖} := by
  let Z (E η : ℝ) : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let F := fun E η (v : (Fin n → ℝ) × (Fin n → ℝ)) =>
    ‖stieltjesVector v.2 (Z E η)-
      freeSpectralMeasureStieltjes (interpolationReferenceMeasure p lo hi ψ v.1) t (Z E η)‖
  have hOpen (E : J) (η : I) : IsOpen {v | R η < F E η v} := by
    have hZ : 0 < (Z E η).im := by simp [Z,Complex.mul_im,hη _ η.property]
    exact isOpen_lt continuous_const
      (((continuous_stieltjesVector_vector hZ).comp continuous_snd).sub
        ((continuous_interpolationReference_freeStieltjes_retained_poles hp₀ hp₁ h hψ ht hZ).comp continuous_fst)).norm
  have hAll : IsOpen (⋃ (E : J) (η : I), {v | R η < F E η v}) :=
    isOpen_iUnion fun E => isOpen_iUnion (hOpen E)
  convert hAll using 1
  ext v
  simp only [F,Z,mem_iUnion,mem_ofPred_eq,Subtype.exists]
  constructor <;> rintro ⟨E,hE,η,hη,hR⟩ <;> exact ⟨E,hE,η,hη,hR⟩

end LevyProbe
