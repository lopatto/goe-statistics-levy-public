module

public import Gaussian.ActualReferencePoissonLower
public import Gaussian.InterpolationInitialPoissonLower
public import Gaussian.InterpolationInitialGeometry

/-! The broad initial poles are consequences of the two actual marginal spectra. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace LevyProbe

/-- Common rank matching and the GOE all-rank envelope preserve both broad
Poisson anchors after replacing the central ranks by the normalized chart. -/
theorem interpolationReference_broadAnchors_of_rank_matching
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {i₀ : Fin n} (hi₀ : i₀ ∈ Icc lo hi) {a b m G R H C L Ux Uy c : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hG : 0 < G) (hbG : b ≤ G)
    (hLm : 0 ≤ L) (hSmall : b+L ≤ G/4) (hbm : b ≤ m) (hR : R+b ≤ G)
    (hUx : 0 ≤ Ux) (hc : 0 < c) (hC : 0 ≤ C)
    {f₀ f₁ : ℝ → ℝ} {x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hCenter : f₀ i₀ = 0)
    (hMatch₀ : ∀ i ∈ Icc lo hi, |x i-f₀ i| ≤ b)
    (hMatch₁ : ∀ i ∈ Icc lo hi, |y i-f₁ i| ≤ b)
    (hRange₀ : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f₀ u| ≤ R)
    (hRange₁ : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f₁ u| ≤ R)
    (hLeft₀ : f₀ lo ≤ -m) (hLeft₁ : f₁ lo ≤ -m)
    (hRight₀ : m ≤ f₀ hi) (hRight₁ : m ≤ f₁ hi) :
    let ψ := affineSpectralPosition f₀ (fun u => f₁ u-f₀ u) a
    let d := affineSpectralPosition x (fun i => y i-x i) a
    let μ := interpolationReferenceMeasure p lo hi ψ d
    let Q := max 1 (4*Ux/c)
    let J := max Q (C*(2*Q*Ux+1))
    Measurable ψ →
    (∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ), |ψ u-ψ v| ≤ L*|u-v|) →
    (∀ i, |y i| ≤ C*(|(i : ℝ)-(i₀ : ℝ)|/(n : ℝ)+b)) →
    (∀ η ≥ G, (stieltjesVector x ⟨0,η⟩).im ≤ Ux) →
    (∀ η ≥ G, (stieltjesVector y ⟨0,η⟩).im ≤ Uy) →
    (∀ η ∈ Icc G H, c ≤ (stieltjesVector x ⟨0,η⟩).im) →
    (∀ η ≥ G, (spectralMeasureStieltjes μ ⟨0,η⟩).im ≤ 8*(Ux+Uy)) ∧
      (∀ η ∈ Icc G H, (c/(2*(J^2+1)))/2 ≤ (spectralMeasureStieltjes μ ⟨0,η⟩).im) := by
  intro ψ d μ Q J hMeas hLip hEnv hX hY hFloor
  have hGeo := affineInterpolation_initialGeometry h.le ha₀ ha₁ hx hy hMatch₀ hMatch₁
    hRange₀ hRange₁ hLeft₀ hLeft₁ hRight₀ hRight₁
  have hSign := interpolationInitial_sign_or_small h.le hbm hR hx hy hMatch₀ hMatch₁
    hRange₀ hLeft₀ hLeft₁ hRight₀ hRight₁
  have hUp := im_interpolationReference_center_le_of_input_anchors hp₀ hp₁ h ha₀ ha₁ x y hMeas hG
    hLm hLip hb hSmall hGeo.2.1 hSign hX hY
  rw [map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hMeas d] at hUp
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hD : 2*Ux/Q ≤ c/2 := by
    apply (div_le_iff₀ hQ₀).2
    have ht : 4*Ux ≤ Q*c := (div_le_iff₀ hc).1 (le_max_right _ _)
    nlinarith only [ht]
  have hCen : |x i₀| ≤ b := by simpa only [hCenter,sub_zero] using hMatch₀ i₀ hi₀
  have hLow (η : ℝ) (hη : η ∈ Icc G H) :
      c/(2*(J^2+1)) ≤ (stieltjesVector d ⟨0,η⟩).im := by
    have hη₀ := hG.trans_le hη.1
    have hQη : η ≤ Q*η := le_mul_of_one_le_left hη₀.le hQ
    exact im_stieltjesVector_affineInitial_ge_of_rank_envelope hx i₀ hη₀ hQ hUx hc hC ha₀ ha₁
      (hbG.trans hη.1) ((hCen.trans hbG).trans (hη.1.trans hQη)) hEnv (hFloor η hη)
      (hX _ (hη.1.trans hQη)) hD
  exact ⟨hUp,im_interpolationReference_center_ge_of_particle_anchors hp₀ hp₁ h hMeas d
    hG hLm hLip hb hSmall hGeo.2.1 hLow⟩

end LevyProbe
