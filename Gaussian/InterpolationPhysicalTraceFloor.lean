module

public import Gaussian.InterpolationPhysicalReferenceBounds
public import Gaussian.ScalarMeasureSubordination

/-! The local initial Poisson floor holds for the physical trace at every positive height. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- At nonnegative variance time the physical subordination point stays in
the narrow shifted energy corridor and above the external imaginary height. -/
theorem interpolationPhysicalTrace_im_bounds
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s E η H c C : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hH : η+Real.sqrt s ≤ H)
    (hPole : ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ Real.sqrt s → w.im ≤ H →
      c ≤ (spectralMeasureStieltjes μ w).im ∧ (spectralMeasureStieltjes μ w).im ≤ C) :
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    let m := freeSpectralMeasureStieltjes μ s z
    c ≤ m.im ∧ m.im ≤ C := by
  intro z m
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have hzr : z.re = E := by simp [z,Complex.mul_re]
  have hZ : 0 < z.im := hz.symm ▸ hη
  have h := freeSpectralMeasureStieltjes_spec μ hs hZ
  change 0 < m.im ∧ spectralMeasureStieltjes μ (z+(s : ℂ)*m)=m at h
  let w := z+(s : ℂ)*m
  have hW : w.im = η+s*m.im := by simp only [w,Complex.add_im,Complex.im_ofReal_mul,hz]
  have hW₀ : 0 < w.im := by
    rw [hW]
    exact add_pos_of_pos_of_nonneg hη (mul_nonneg hs h.1.le)
  have hMove : ‖w-z‖ ≤ Real.sqrt s := by
    rcases eq_or_lt_of_le hs with he | hs₀
    · subst s
      simp [w]
    · unfold w
      rw [add_sub_cancel_left]
      exact norm_subordination_shift_le_sqrt μ hs₀ hZ.le h.1 h.2
  have hRe : |w.re-E| ≤ Real.sqrt s := by
    rw [← hzr,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hMove
  have hIm : w.im ≤ H := by
    have hGap := ((le_abs_self _).trans (Complex.abs_im_le_norm (w-z))).trans hMove
    rw [Complex.sub_im,hz] at hGap
    linarith only [hGap,hH]
  have hBound := hPole w hW₀ hRe hIm
  rw [show spectralMeasureStieltjes μ w = m from h.2] at hBound
  exact hBound

end LevyProbe
