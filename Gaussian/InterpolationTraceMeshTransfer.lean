module

public import Gaussian.AffinePhysicalTraceModulus
public import Gaussian.AffineInterpolationCenter
public import Gaussian.SpectralVectorContinuity

/-! Passing a sharp conditional Gaussian trace estimate from the time-label mesh to the path. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The exact mixed reference has a uniform positive-height continuity bound
in the two interpolation coordinates. -/
theorem norm_interpolationReference_freeStieltjes_sub_le_time_and_label
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {base speed : ℝ → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    (v d : Fin n → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hB : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), |speed x| ≤ D) (hP : ∀ i, |d i| ≤ D)
    {z : ℂ} (hz : 0 < z.im) {a b s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let ν := fun α => interpolationReferenceMeasure p lo hi (affineSpectralPosition base speed α)
      (affineSpectralPosition v d α)
    ‖freeSpectralMeasureStieltjes (ν a) s z-freeSpectralMeasureStieltjes (ν b) t z‖ ≤
      ((t-s)/z.im+D*|a-b|)/z.im^2 := by
  intro ν
  let μ := interpolationBaseLabelMeasure p lo hi
  let φ := interpolationExtendedPath lo hi base v
  let χ := interpolationExtendedPath lo hi speed d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  have hφ : Measurable φ := measurable_interpolationExtendedPath lo hi hBase v
  have hχ : Measurable χ := measurable_interpolationExtendedPath lo hi hSpeed d
  have hSpeed' : ∀ᵐ x ∂μ, |χ x| ≤ D := ae_of_all _
    (abs_interpolationExtendedPath_le lo hi speed d hD hB hP)
  have hResult := norm_affineFreeSpectralMeasureStieltjes_sub_le_of_time_le μ hφ hχ hD hSpeed'
    hz (a := a) (b := b) hs hst
  have hRef (α : ℝ) : μ.map (affineSpectralPosition φ χ α) = ν α :=
    (interpolationReferenceMeasure_eq_map_affine hp₀ hp₁ h.le hBase hSpeed v d α).symm
  change ‖freeSpectralMeasureStieltjes (μ.map (affineSpectralPosition φ χ a)) s z-
    freeSpectralMeasureStieltjes (μ.map (affineSpectralPosition φ χ b)) t z‖ ≤ _ at hResult
  rwa [hRef,hRef] at hResult

/-- A pointwise mesh estimate transfers through both the exact finite and
mixed transforms with the explicit reciprocal-height errors. -/
theorem norm_interpolationTraceDeviation_le_of_mesh
    {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : 0 < z.im)
    {u v : Fin n → ℝ} {m₀ m₁ : ℂ} {R C D Δ τ : ℝ}
    (hC : 0 ≤ C) (hP : ∀ i, |u i-v i| ≤ C)
    (hNode : ‖stieltjesVector u z-m₀‖ ≤ R)
    (hRef : ‖m₀-m₁‖ ≤ (τ/z.im+D*Δ)/z.im^2) :
    ‖stieltjesVector v z-m₁‖ ≤ R+(C+τ/z.im+D*Δ)/z.im^2 := by
  have hFinite₀ := norm_stieltjesVector_sub_le_of_coordinate_displacement hn hz hC hP
  have hFinite : ‖stieltjesVector v z-stieltjesVector u z‖ ≤ C/z.im^2 := by
    rwa [norm_sub_rev]
  have hSplit : stieltjesVector v z-m₁ =
      (stieltjesVector v z-stieltjesVector u z)+(stieltjesVector u z-m₀)+(m₀-m₁) := by ring
  rw [hSplit]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hFinite hNode)) hRef)).trans_eq ?_
  ring

/-- The smaller fixed bulk fraction stays in the larger fraction at a
nearby mesh label when the endpoints move by less than the margin. -/
theorem scaledBulkWindow_subset_of_endpoint_motion
    {q q' A B A' B' G δ : ℝ} (hq : q ≤ q') (hq' : 0 ≤ q') (hA : A ≤ -G) (hB : G ≤ B)
    (hLower : |A'-A| ≤ δ) (hUpper : |B'-B| ≤ δ) (hMargin : q'*δ ≤ (q'-q)*G) :
    Icc (q*A) (q*B) ⊆ Icc (q'*A') (q'*B') := by
  intro x hx
  have hNeg := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hq)
  have hPos := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hq)
  have hLeft := mul_le_mul_of_nonneg_left (abs_le.mp hLower).2 hq'
  have hRight := mul_le_mul_of_nonneg_left (abs_le.mp hUpper).1 hq'
  exact ⟨by linarith only [hx.1,hLeft,hNeg,hMargin],by linarith only [hx.2,hRight,hPos,hMargin]⟩

end LevyProbe
