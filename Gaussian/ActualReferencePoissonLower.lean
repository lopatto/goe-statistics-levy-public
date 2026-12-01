module

public import Gaussian.ActualInterpolationAnchor
public import Gaussian.PoissonMassCutoffs

/-! Positive physical lower bounds throughout the normalized interpolation rectangle. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Relative initial matching also transfers the lower Poisson anchors. -/
theorem im_interpolationReference_center_ge_of_particle_anchors
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (particles : Fin n → ℝ)
    {L b G U H : ℝ} (hG : 0 < G) (hL : 0 ≤ L)
    (hLip : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ), |path u-path v| ≤ L*|u-v|)
    (hb : 0 ≤ b) (hMatch : b+L ≤ G/4)
    (hRanks : ∀ i ∈ Icc lo hi, |particles i-path i| ≤ b)
    (hAnchors : ∀ η ∈ Icc G H, U ≤ (stieltjesVector particles ⟨0,η⟩).im) :
    ∀ η ∈ Icc G H, U/2 ≤ (spectralMeasureStieltjes
      (interpolationReferenceMeasure p lo hi path particles) ⟨0,η⟩).im := by
  intro η hη
  have hRel := im_stieltjesVector_comparable_interpolationReference hp₀ hp₁ h hPath particles
    hL hLip hb hRanks (z := ⟨0,η⟩) (hG.trans_le hη.1) (by
      change b+L ≤ η/4
      linarith only [hMatch,hη.1])
  linarith only [hAnchors η hη,hRel.2.2]

/-- Linear mass in the physical core and broad center anchors give a
strictly positive Poisson bound uniformly at all intermediary heights. -/
theorem min_le_im_spectralMeasureStieltjes_of_mass_and_anchors
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℂ} (hw : 0 < w.im)
    {r G H c C : ℝ} (hr : 0 < r) (hrG : r ≤ G) (hTop : w.im ≤ H)
    (hRe : |w.re| ≤ G) (hc : 0 ≤ c)
    (hMass : ∀ y ∈ Ioc (0 : ℝ) r, c*y ≤ μ.real (Icc (w.re-y) (w.re+y)))
    (hAnchor : ∀ y ∈ Icc G H, C ≤ (spectralMeasureStieltjes μ ⟨0,y⟩).im) :
    min (c*r/(2*G)) (C/3) ≤ (spectralMeasureStieltjes μ w).im := by
  have hG : 0 < G := hr.trans_le hrG
  by_cases hLarge : G ≤ w.im
  · have hComp := im_spectralMeasureStieltjes_le_three_at_shift μ hw
      (E := 0) (A := w.re) (by simpa only [zero_sub,abs_neg] using hRe.trans hLarge)
    have h := (hAnchor w.im ⟨hLarge,hTop⟩).trans hComp
    refine (min_le_right _ _).trans ?_
    change C/3 ≤ (spectralMeasureStieltjes μ ⟨w.re,w.im⟩).im
    linarith only [h]
  · refine (min_le_left _ _).trans ?_
    have hyG : w.im ≤ G := le_of_not_ge hLarge
    by_cases hSmall : w.im ≤ r
    · have hM := hMass w.im ⟨hw,hSmall⟩
      have hComp := measureReal_heightBall_div_le_im_spectralMeasureStieltjes μ hw
      refine (show c*r/(2*G) ≤ c/2 by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hG) (by norm_num)]
        nlinarith only [mul_le_mul_of_nonneg_left hrG hc]).trans ?_
      exact ((le_div_iff₀ (mul_pos (by norm_num) hw)).mpr (by linarith only [hM])).trans hComp
    · have hR : r ≤ w.im := le_of_not_ge hSmall
      have hB := measureReal_ball_mul_poissonFloor_le_im_spectralMeasureStieltjes μ
        (E := w.re) hw hr.le
      have hPd : (1 : ℝ)/(2*G) ≤ w.im/(r^2+w.im^2) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hG) (by positivity),one_mul]
        have hSq := pow_le_pow_left₀ hr.le hR 2
        nlinarith only [hSq,mul_le_mul_of_nonneg_right hyG hw.le]
      have hMassr := hMass r ⟨hr,le_rfl⟩
      have hL := mul_le_mul hMassr hPd (by positivity) (by positivity)
      exact ((show c*r/(2*G) = (c*r)*(1/(2*G)) by ring).le.trans hL).trans hB

end LevyProbe
