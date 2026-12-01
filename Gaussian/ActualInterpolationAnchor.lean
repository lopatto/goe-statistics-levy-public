module

public import Gaussian.InterpolationInitialPoisson
public import Gaussian.InterpolationReferenceTransport

/-! The broad center anchors of the physical reference follow from the input spectra. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- Relative central matching transfers the broad scale imaginary upper
bounds of the two starting spectra to the actual normalized reference. -/
theorem im_interpolationReference_center_le_of_input_anchors
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (x y : Fin n → ℝ)
    {path : ℝ → ℝ} (hPath : Measurable path) {L b G Ux Uy : ℝ} (hG : 0 < G) (hL : 0 ≤ L)
    (hLip : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ), |path u-path v| ≤ L*|u-v|)
    (hb : 0 ≤ b) (hMatch : b+L ≤ G/4)
    (hRanks : ∀ i ∈ Icc lo hi, |affineSpectralPosition x (fun j => y j-x j) a i-path i| ≤ b)
    (hSign : ∀ i, |x i| ≤ G ∨ (0 ≤ x i ∧ 0 ≤ y i) ∨ (x i ≤ 0 ∧ y i ≤ 0))
    (hX : ∀ η ≥ G, (stieltjesVector x ⟨0,η⟩).im ≤ Ux)
    (hY : ∀ η ≥ G, (stieltjesVector y ⟨0,η⟩).im ≤ Uy) :
    ∀ η ≥ G,
      (spectralMeasureStieltjes ((interpolationBaseLabelMeasure p lo hi).map
        (interpolationExtendedPath lo hi path (affineSpectralPosition x (fun j => y j-x j) a))) ⟨0,η⟩).im
        ≤ 8*(Ux+Uy) := by
  intro η hη
  let particles := affineSpectralPosition x (fun j => y j-x j) a
  let z : ℂ := ⟨0,η⟩
  change (spectralMeasureStieltjes ((interpolationBaseLabelMeasure p lo hi).map
    (interpolationExtendedPath lo hi path particles)) z).im ≤ _
  rw [map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hPath particles]
  have hRel := im_stieltjesVector_comparable_interpolationReference hp₀ hp₁ h hPath particles
    hL hLip hb hRanks (z := z) (hG.trans_le hη) (by
      change b+L ≤ η/4
      linarith only [hMatch,hη])
  have hInit := im_stieltjesVector_affineInitial_le x y (hG.trans_le hη) ha₀ ha₁
    (fun i => (hSign i).imp (fun hs => hs.trans hη) id)
  linarith only [hRel.2.1,hInit,hX η hη,hY η hη]

end LevyProbe
