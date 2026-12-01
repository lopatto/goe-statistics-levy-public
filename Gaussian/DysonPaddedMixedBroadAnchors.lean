module

public import Gaussian.DysonPaddedBroadLower
public import Gaussian.DysonPaddedCenteredTrace
public import Gaussian.InterpolationPolesOfMatchedStarts

/-! Broad initial Poisson anchors for Appendix C's two-center padded interpolation.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The original centered column bounds survive padding and energy
compression. A ghost separation of one costs at most one in the ceiling. -/
theorem dysonPadded_nativeCenterPoisson_bounds {n : ℕ} (i : Fin (n+1))
    (x : Fin (n+1) → ℝ) {outer gap E G H U c : ℝ}
    (hGap : 0 ≤ gap) (hOuter : |E|+1 ≤ outer) (hG : 0 < G) :
    let a := dysonPaddedEnergyScale n
    let X := dysonPaddedCenteredInput i outer gap E x
    (∀ η ≥ G, (stieltjesVector (fun i => x i-E) ⟨0,η⟩).im ≤ U) →
    (∀ η ∈ Icc G H, c ≤ (stieltjesVector (fun i => x i-E) ⟨0,η⟩).im) →
    (∀ η ≥ a*G, (stieltjesVector X ⟨0,η⟩).im ≤ U+1) ∧
      (∀ η ∈ Icc (a*G) (a*H), c ≤ (stieltjesVector X ⟨0,η⟩).im) := by
  intro a X hUp hLow
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hDist : 1 ≤ outer-|E| := by linarith only [hOuter]
  have hOuter' : |E| < outer := by linarith only [hOuter]
  have hGhost : ((n:ℝ)/((n+1:ℕ):ℝ))*(outer-|E|)⁻¹ ≤ 1 := by
    have hN : 0 < (((n+1:ℕ):ℝ)) := by positivity
    have hCoeff : (n:ℝ)/((n+1:ℕ):ℝ) ≤ 1 :=
      (div_le_one hN).2 (by push_cast; linarith)
    have hInv : (outer-|E|)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ hDist
    exact mul_le_one₀ hCoeff (inv_nonneg.2 (zero_le_one.trans hDist)) hInv
  have hBound (η : ℝ) (hη : a*G ≤ η) :
      0 ≤ η ∧ G ≤ η/a := ⟨(mul_nonneg ha.le hG.le).trans hη,
        (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hη)⟩
  refine ⟨?_,?_⟩
  · intro η hη
    obtain ⟨hη₀,hηG⟩ := hBound η hη
    have hNonneg : 0 ≤ (stieltjesVector (fun j => x j-E) ⟨0,η/a⟩).im := by
      rw [stieltjesVector_im]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ => div_nonneg (div_nonneg hη₀ ha.le) (Complex.normSq_nonneg _))
    have hP := im_dysonPaddedCenteredInput_bounds i x hGap hOuter' hη₀
      (lower := 0) (upper := U) hNonneg (hUp _ hηG)
    exact hP.2.trans (add_le_add_right hGhost U)
  · intro η hη
    obtain ⟨hη₀,hηG⟩ := hBound η hη.1
    have hηH : η/a ≤ H := (div_le_iff₀ ha).2 (by simpa only [mul_comm] using hη.2)
    exact (im_dysonPaddedCenteredInput_bounds i x hGap hOuter' hη₀
      (hLow _ ⟨hηG,hηH⟩) (hUp _ hηG)).1

/-- The genuine GOE native envelope is needed only for the ranks
selected by the deformed central Poisson count. Arbitrary remote ghost
ranks in the padded array are therefore allowed. -/
theorem dysonPadded_mixedReference_broadAnchors
    {n r : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {lo hi : Fin (2*n+1)} (h : lo < hi) (hmid : dysonPaddedMiddle n ∈ Icc lo hi)
    (i : Fin (n+1)) (hLeft : r ≤ i.val) (hRight : i.val+r ≤ n)
    (outer gap : ℝ) (y : Fin (n+1) → ℝ) {X : Fin (2*n+1) → ℝ}
    {fX fY : ℝ → ℝ} (hXmono : Monotone X)
    {α G η₀ H D Ux Uy c C b e m R L : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) (hG : 0 < G) (hGη : G ≤ η₀) (hηH : η₀ ≤ H)
    (hD : 1 ≤ D) (hUx : 0 ≤ Ux) (hUy : 0 ≤ Uy) (hc : 0 < c) (hC : 0 ≤ C)
    (he : dysonPaddedEnergyScale n*e ≤ G)
    (hRadius : 2*(D*η₀)*Ux*((2*n+1:ℕ):ℝ) ≤ (r:ℝ)) (hTail : 2*Ux/D ≤ c/2)
    (hNative : ∀ j : Fin (n+1),
      |y j| ≤ C*(|(j.val:ℝ)-(i.val:ℝ)|/((n+1:ℕ):ℝ)+e))
    (hb : 0 ≤ b) (hL : 0 ≤ L) (hSmall : b+L ≤ G/4) (hbm : b ≤ m) (hR : R+b ≤ G)
    (hCenter : fX (dysonPaddedMiddle n) = 0)
    (hRangeX : ∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |fX u| ≤ R)
    (hRangeY : ∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |fY u| ≤ R)
    (hLX : fX lo ≤ -m) (hLY : fY lo ≤ -m) (hRX : m ≤ fX hi) (hRY : m ≤ fY hi)
    (hMatchX : ∀ j ∈ Icc lo hi, |X j-fX j| ≤ b)
    (hUpX : ∀ η ≥ G, (stieltjesVector X ⟨0,η⟩).im ≤ Ux)
    (hLowX : ∀ η ∈ Icc G η₀, c ≤ (stieltjesVector X ⟨0,η⟩).im) :
    let a := dysonPaddedEnergyScale n
    let Y := dysonPaddedCenteredInput i outer gap 0 y
    let ψ := affineSpectralPosition fY (fun z => fX z-fY z) α
    let v := affineSpectralPosition Y (fun j => X j-Y j) α
    let μ := interpolationReferenceMeasure p lo hi ψ v
    let J := max D (C*(2*D*Ux+1))
    let V := (η₀*(c/(2*(J^2+1)))/H)/2
    Monotone Y → (∀ j ∈ Icc lo hi, |Y j-fY j| ≤ b) →
    (∀ η ≥ G, (stieltjesVector Y ⟨0,η⟩).im ≤ Uy) →
    Measurable ψ →
    (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), ∀ v ∈ Icc (lo:ℝ) (hi:ℝ), |ψ u-ψ v| ≤ L*|u-v|) →
    (∀ η ≥ G, (spectralMeasureStieltjes μ ⟨0,η⟩).im ≤ 8*(Ux+Uy)) ∧
      ∀ η ∈ Icc G H, V ≤ (spectralMeasureStieltjes μ ⟨0,η⟩).im := by
  intro a Y ψ v μ J V hYmono hMatchY hUpY hMeas hLip
  have hα₀ : 0 ≤ 1-α := sub_nonneg.mpr hα.2
  have hα₁ : 1-α ≤ 1 := sub_le_self _ hα.1
  have hGraph := affineInterpolation_initialGeometry h.le hα₀ hα₁ hXmono hYmono hMatchX hMatchY
    hRangeX hRangeY hLX hLY hRX hRY
  simp only [affineSpectralPosition_swap] at hGraph
  have hbG : b ≤ G := by linarith only [hSmall,hL,hG]
  have hCen : |X (dysonPaddedMiddle n)| ≤ D*G := by
    have hCen := hMatchX (dysonPaddedMiddle n) hmid
    rw [hCenter,sub_zero] at hCen
    exact (hCen.trans hbG).trans (le_mul_of_one_le_left hG.le hD)
  have hUpXD (η : ℝ) (hη : η ∈ Icc G η₀) :
      (stieltjesVector X ⟨0,D*η⟩).im ≤ Ux :=
    hUpX _ (hη.1.trans (le_mul_of_one_le_left (hG.trans_le hη.1).le hD))
  have hLow := im_dysonPaddedAffineInitial_ge_of_native_anchor hXmono i hLeft hRight outer gap y
    ⟨hα₀,hα₁⟩ hG hGη hηH hD hUx hc hC he hCen hLowX hUpXD hRadius hTail hNative
  change ∀ η ∈ Icc G H, η₀*(c/(2*(J^2+1)))/H ≤
    (stieltjesVector (affineSpectralPosition X (fun j => a*dysonPaddedStart i outer gap y j-X j) (1-α))
      ⟨0,η⟩).im at hLow
  have hY (j : Fin (2*n+1)) : a*dysonPaddedStart i outer gap y j = Y j := by
    simp [Y,dysonPaddedCenteredInput,a]
  simp_rw [hY,affineSpectralPosition_swap] at hLow
  have hSign := interpolationInitial_sign_or_small h.le hbm hR hXmono hYmono hMatchX hMatchY
    hRangeX hLX hLY hRX hRY
  have hMeas' : Measurable (affineSpectralPosition fX (fun z => fY z-fX z) (1-α)) := by
    rw [affineSpectralPosition_swap]
    exact hMeas
  have hLip' : ∀ u ∈ Icc (lo:ℝ) (hi:ℝ), ∀ v ∈ Icc (lo:ℝ) (hi:ℝ),
      |affineSpectralPosition fX (fun z => fY z-fX z) (1-α) u-
        affineSpectralPosition fX (fun z => fY z-fX z) (1-α) v| ≤ L*|u-v| := by
    rw [affineSpectralPosition_swap]; exact hLip
  have hMatch' : ∀ j ∈ Icc lo hi,
      |affineSpectralPosition X (fun i => Y i-X i) (1-α) j-
        affineSpectralPosition fX (fun z => fY z-fX z) (1-α) j| ≤ b := by
    rw [affineSpectralPosition_swap,affineSpectralPosition_swap]
    exact hGraph.2.1
  have hUp := im_interpolationReference_center_le_of_input_anchors hp₀ hp₁ h hα₀ hα₁ X Y hMeas'
    hG hL hLip' hb hSmall hMatch' hSign hUpX hUpY
  simp only [affineSpectralPosition_swap] at hUp
  rw [map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hMeas v] at hUp
  exact ⟨hUp,im_interpolationReference_center_ge_of_particle_anchors hp₀ hp₁ h hMeas v
    hG hL hLip hb hSmall hGraph.2.1 hLow⟩

end LevyProbe
