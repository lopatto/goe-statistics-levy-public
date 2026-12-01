module

public import Gaussian.AffinePhysicalBulkRegularity
public import Gaussian.InterpolationReferenceTransport
public import Gaussian.InterpolationReferenceMass

/-! The moving center of the normalized finite interpolation reference. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- A uniform speed bound on the central labels and on the exterior particles
is retained on the common real label space. -/
theorem abs_interpolationExtendedPath_le {n : ℕ} (lo hi : Fin n)
    (speed : ℝ → ℝ) (d : Fin n → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hS : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), |speed x| ≤ D)
    (hP : ∀ i, |d i| ≤ D) (x : ℝ) :
    |interpolationExtendedPath lo hi speed d x| ≤ D := by
  unfold interpolationExtendedPath
  split_ifs with hx hk
  · exact hS x hx
  · exact hP _
  · simpa only [abs_zero] using hD

/-- The actual mixed reference, with its clipped continuous segment
and its exterior particles, has the positive-time physical center derivative. -/
theorem hasDerivWithinAt_interpolationReference_center
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {base speed : ℝ → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    (v d : Fin n → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hS : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), |speed x| ≤ D)
    (hP : ∀ i, |d i| ≤ D)
    {s : Set ℝ} {a t r low high L : ℝ}
    (ha : a ∈ s) (ht : 0 < t) (hr : Real.sqrt t < r) (hL : 0 < L)
    (hGeom : ∀ b ∈ s, let ψ := affineSpectralPosition base speed b
      ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)) ∧
      StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)) ∧
      (∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
        |ψ x-ψ y| ≤ L*|x-y|) ∧
      ψ lo+Real.sqrt t+r ≤ low ∧ high+Real.sqrt t+r ≤ ψ hi)
    (E : ℝ → ℝ) (hE : ∀ b ∈ s, E b ∈ Ioo low high) (rank : ℝ)
    (hRank : ∀ b ∈ s,
      let ν := interpolationReferenceMeasure p lo hi
        (affineSpectralPosition base speed b) (affineSpectralPosition v d b)
      spectralMeasureFreeCDFAt ν t (E b : ℂ) (freeSpectralMeasureStieltjes ν t (E b : ℂ)) = rank) :
    let μ := interpolationBaseLabelMeasure p lo hi
    let φ := interpolationExtendedPath lo hi base v
    let χ := interpolationExtendedPath lo hi speed d
    let m := fun (b e : ℝ) => freeSpectralMeasureStieltjes
      (interpolationReferenceMeasure p lo hi (affineSpectralPosition base speed b)
        (affineSpectralPosition v d b)) t (e : ℂ)
    let f := affineSpectralKernel φ χ a ((E a : ℂ)+(t : ℂ)*m a (E a))
    let u := (∫ x, (χ x:ℂ)*f x ∂μ).im/(m a (E a)).im
    let K := ∫ x, (f x)^2 ∂μ
    let R := ∫ x, (χ x:ℂ)*(f x)^2 ∂μ
    HasDerivWithinAt E u s a ∧ |u| ≤ D ∧
      HasDerivWithinAt (fun b => (m b (E b)).re)
        ((((u:ℂ)*K-R)/(1-(t : ℂ)*K)).re) s a := by
  intro μ φ χ m f u K R
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  have hφ : Measurable φ := measurable_interpolationExtendedPath lo hi hBase v
  have hχ : Measurable χ := measurable_interpolationExtendedPath lo hi hSpeed d
  have hSpeed' : ∀ᵐ x ∂μ, |χ x| ≤ D :=
    ae_of_all _ (abs_interpolationExtendedPath_le lo hi speed d hD hS hP)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hConst : 0 < 2/((n : ℝ)*L) := div_pos (by norm_num) (mul_pos hN hL)
  have hRef (b : ℝ) :
      μ.map (affineSpectralPosition φ χ b) =
        interpolationReferenceMeasure p lo hi (affineSpectralPosition base speed b)
          (affineSpectralPosition v d b) :=
    (interpolationReferenceMeasure_eq_map_affine hp₀ hp₁ h.le hBase hSpeed v d b).symm
  have hMass : ∀ b ∈ s, ∀ E ∈ Ioo low high, ∀ e : ℝ, |e-E| ≤ Real.sqrt t →
      ∀ y ∈ Ioo (0 : ℝ) r, (2/((n : ℝ)*L))*y ≤
        (μ.map (affineSpectralPosition φ χ b)).real (Icc (e-y) (e+y)) := by
    intro b hb E' hE' e he y hy
    rw [hRef]
    have he' := abs_le.mp he
    obtain ⟨hCont,hStrict,hLip,hLow,hHigh⟩ := hGeom b hb
    exact interpolationReferenceMeasure_real_ball_ge hp₀ hp₁ h
      (measurable_affineSpectralPosition hBase hSpeed b) hCont hStrict
      (affineSpectralPosition v d b) hL hLip hy.1.le
        (by linarith only [hLow,hE'.1,he'.1,hy.2])
        (by linarith only [hHigh,hE'.2,he'.2,hy.2])
  have hRank' : ∀ b ∈ s, affineFreeCDFAt μ φ χ t b (E b : ℂ)
      (freeSpectralMeasureStieltjes (μ.map (affineSpectralPosition φ χ b)) t (E b : ℂ)) =
        rank := by
    intro b hb
    rw [affineFreeCDFAt_eq_spectralMeasureFreeCDFAt_map μ hφ hχ,hRef]
    exact hRank b hb
  have h := hasDerivWithinAt_freeSpectralMeasureStieltjes_affine_center μ hφ hχ hSpeed'
    ha ht hConst hr hMass E hE rank hRank'
  simpa only [hRef,m,f,u,K,R] using h

end LevyProbe
