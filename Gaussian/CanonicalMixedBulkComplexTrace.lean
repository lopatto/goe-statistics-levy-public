module

public import Gaussian.CanonicalMixedBulkWindow
public import Gaussian.InterpolationPhysicalReferenceBounds

/-! The actual canonical mixed reference is complex Lipschitz up to its real branch. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The initial squared-pole bound controls the full complex modulus on the
same real strip as the physical free branch. -/
theorem CanonicalMixedBulkWindow.norm_trace_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {E R T t₀ c D b V P ρ₀ : ℝ} (h : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    (hc : 0 < c) (ht₀ : 0 < t₀) (hP : 0 ≤ P) (hSmall : T*(P/t₀) ≤ 1/2)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) T) {z₀ z₁ : ℂ}
    (hz₀ : z₀.re ∈ Ioo (E-2*R) (E+2*R)) (hz₁ : z₁.re ∈ Ioo (E-2*R) (E+2*R))
    (hη₀ : 0 ≤ z₀.im) (hη₁ : 0 ≤ z₁.im) :
    ‖freeSpectralMeasureStieltjes μ t z₁-freeSpectralMeasureStieltjes μ t z₀‖ ≤ 2*(P/t₀)*‖z₁-z₀‖ := by
  let m := freeSpectralMeasureStieltjes μ t
  have hFix (z : ℂ) (hE : z.re ∈ Ioo (E-2*R) (E+2*R)) (hη : 0 ≤ z.im) :
      0 < (m z).im ∧ spectralMeasureStieltjes μ (z+(t:ℂ)*m z) = m z := by
    rcases eq_or_lt_of_le hη with hZero | hPos
    · have hZ : z = (z.re:ℂ) := by apply Complex.ext <;> simp [← hZero]
      have hp := h.physical t ht z.re hE
      exact hZ ▸ ⟨(div_pos_iff_of_pos_right Real.pi_pos).1 (hc.trans_le hp.1), hp.2.2.1⟩
    · exact freeSpectralMeasureStieltjes_spec μ ht.1.le hPos
  obtain ⟨hm₀,hf₀⟩ := hFix z₀ hz₀ hη₀
  obtain ⟨hm₁,hf₁⟩ := hFix z₁ hz₁ hη₁
  let w (z : ℂ) := z+(t:ℂ)*m z
  have hWi (z : ℂ) (hη : 0 ≤ z.im) (hm : 0 < (m z).im) : 0 < (w z).im := by
    dsimp only [w]
    rw [Complex.add_im,Complex.im_ofReal_mul]
    exact add_pos_of_nonneg_of_pos hη (mul_pos ht.1 hm)
  have hB := div_nonneg hP ht₀.le
  apply norm_physicalReference_sub_le_of_pole_segment μ ht.1.le hB
    ((mul_le_mul_of_nonneg_right ht.2 hB).trans hSmall) (hWi z₀ hη₀ hm₀) (hWi z₁ hη₁ hm₁) hf₀ hf₁
  have hRe (z : ℂ) (hZ : z.re ∈ Ioo (E-2*R) (E+2*R)) (hη : 0 ≤ z.im)
      (hm : 0 < (m z).im) (hf : spectralMeasureStieltjes μ (w z) = m z) :
      |(w z).re-E| ≤ 2*R+Real.sqrt T := by
    have hPz : |z.re-E| ≤ 2*R := abs_le.2
      ⟨by linarith only [hZ.1],by linarith only [hZ.2]⟩
    have hΔ : |(w z).re-z.re| ≤ Real.sqrt T := by
      rw [← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [show w z-z = (t:ℂ)*m z by dsimp only [w]; ring]
      exact (norm_subordination_shift_le_sqrt μ ht.1 hη hm hf).trans (Real.sqrt_le_sqrt ht.2)
    exact ((abs_sub_le (w z).re z.re E).trans (add_le_add hΔ hPz)).trans_eq (add_comm _ _)
  intro a ha
  let u := w z₀+(a:ℂ)*(w z₁-w z₀)
  have hIm : 0 < u.im := by
    have he : u.im = (1-a)*(w z₀).im+a*(w z₁).im := by
      simp only [u,Complex.add_im,Complex.im_ofReal_mul,Complex.sub_im]
      ring
    rw [he]
    rcases eq_or_lt_of_le ha.1 with he | he
    · simpa only [← he,sub_zero,one_mul,zero_mul,add_zero] using hWi z₀ hη₀ hm₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) (hWi z₀ hη₀ hm₀).le)
        (mul_pos he (hWi z₁ hη₁ hm₁))
  have hU : |u.re-E| ≤ 2*R+Real.sqrt T := by
    have he : u.re-E = (1-a)*((w z₀).re-E)+a*((w z₁).re-E) := by
      simp only [u,Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha.2),abs_of_nonneg ha.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hRe z₀ hz₀ hη₀ hm₀ hf₀) (sub_nonneg.mpr ha.2))
      (mul_le_mul_of_nonneg_left (hRe z₁ hz₁ hη₁ hm₁ hf₁) ha.1)).trans_eq (by ring)
  exact (h.initialPole u hIm hU).2

end LevyProbe
