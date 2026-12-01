module

public import Gaussian.DeformedShiftVarianceContourBiDisk

/-! A high edge or a remote spectral edge makes the filtered logarithmic
kernel polynomially small independently of the other spectral height. -/

@[expose] public section
noncomputable section

open Set Function

namespace LevyProbe

theorem continuousOn_uncurry_deformedShiftVarianceContourFilteredKernel
    {K : ℂ → ℂ → ℂ}
    (hK : let S := {v : ℂ | v.im ≠ 0}; AnalyticOnNhd ℂ (uncurry K) (S ×ˢ S)) :
    let S := {v : ℂ | v.im ≠ 0}
    ContinuousOn (uncurry (deformedShiftVarianceContourFilteredKernel K)) (S ×ˢ S) := by
  intro S
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hZ := analyticOnNhd_deriv_prod_first (hS.prod hS) hK
  have hW := analyticOnNhd_deriv_prod_second (hS.prod hS) hK
  have hZW := analyticOnNhd_deriv_prod_second (hS.prod hS) hZ
  have hA : Continuous (fun p : ℂ × ℂ => (p.1.im:ℂ)*Complex.I) :=
    ((Complex.continuous_ofReal.comp Complex.continuous_im).comp continuous_fst).mul continuous_const
  have hB : Continuous (fun p : ℂ × ℂ => (p.2.im:ℂ)*Complex.I) :=
    ((Complex.continuous_ofReal.comp Complex.continuous_im).comp continuous_snd).mul continuous_const
  exact (((hK.continuousOn.sub (hA.continuousOn.mul hZ.continuousOn)).sub
    (hB.continuousOn.mul hW.continuousOn)).add
      ((hA.continuousOn.mul hB.continuousOn).mul hZW.continuousOn))

theorem norm_deformedShiftVarianceContourFilteredLog_le_of_high
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (hHigh : h ≤ |z.im| ∨ h ≤ |w.im|)
    (hSmall : 4*Real.sqrt t ≤ h) :
    ‖deformedShiftVarianceContourFilteredKernel (deformedShiftVarianceContourLog u t) z w‖ ≤
      27*Real.sqrt t/h := by
  have hUpper := norm_deformedShiftVarianceContourFilteredKernel_le_of_halfHeight_disks
    (analyticOnNhd_uncurry_deformedShiftVarianceContourLog hn u ht) hz hw (M:=3*Real.sqrt t/h)
  refine (hUpper ?_).trans_eq (by ring)
  intro p hp q hq
  have hP := half_abs_im_le_of_mem_closedBall hp
  have hQ := half_abs_im_le_of_mem_closedBall hq
  have hp₀ : p.im ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hz)).trans_le hP)
  have hq₀ : q.im ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hw)).trans_le hQ)
  have h₂ : 2*Real.sqrt t ≤ h/2 := by linarith only [hSmall]
  rcases hHigh with hZ | hW
  · exact (norm_deformedShiftVarianceContourLog_le_of_abs_height hn u ht (half_pos hh)
      (by linarith only [hP,hZ]) hq₀ h₂).trans_eq (by ring)
  · rw [deformedShiftVarianceContourLog_symm]
    exact (norm_deformedShiftVarianceContourLog_le_of_abs_height hn u ht (half_pos hh)
      (by linarith only [hQ,hW]) hp₀ h₂).trans_eq (by ring)

private theorem half_abs_re_le_on_halfHeight_disk
    {z w : ℂ} {R : ℝ} (hz : R ≤ |z.re|) (hY : |z.im| ≤ R)
    (hw : w ∈ Metric.closedBall z (|z.im|/2)) :
    R/2 ≤ |w.re| := by
  have hM := (Complex.abs_re_le_norm (w-z)).trans (by
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw)
  have hA := abs_add_le w.re (z.re-w.re)
  rw [show w.re+(z.re-w.re)=z.re by ring,abs_sub_comm z.re w.re] at hA
  rw [Complex.sub_re] at hM
  linarith only [hz,hY,hM,hA]

theorem norm_deformedShiftVarianceContourFilteredLog_le_of_remote
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hFar : (R ≤ |z.re| ∧ |z.im| ≤ R) ∨ (R ≤ |w.re| ∧ |w.im| ≤ R))
    (hSmall : Real.sqrt t ≤ R/8) (hSpect : ∀ j, |eigenvalue u j| ≤ R/8) :
    ‖deformedShiftVarianceContourFilteredKernel (deformedShiftVarianceContourLog u t) z w‖ ≤
      54*Real.sqrt t/R := by
  have hUpper := norm_deformedShiftVarianceContourFilteredKernel_le_of_halfHeight_disks
    (analyticOnNhd_uncurry_deformedShiftVarianceContourLog hn u ht) hz hw (M:=6*Real.sqrt t/R)
  refine (hUpper ?_).trans_eq (by ring)
  intro p hp q hq
  have hp₀ : p.im ≠ 0 := abs_pos.mp
    ((half_pos (abs_pos.mpr hz)).trans_le (half_abs_im_le_of_mem_closedBall hp))
  have hq₀ : q.im ≠ 0 := abs_pos.mp
    ((half_pos (abs_pos.mpr hw)).trans_le (half_abs_im_le_of_mem_closedBall hq))
  have hR₀ := half_pos hR
  have hB (v w' : ℂ) (hv : v.im ≠ 0) (hw' : w'.im ≠ 0) (hW' : R/2 ≤ |w'.re|) :
      ‖deformedShiftVarianceContourLog u t v w'‖ ≤ 6*Real.sqrt t/R := by
    have hPole (j : Fin n) : ‖deformedShiftSubordinatePole u t w' j‖ ≤ 4/R := by
      have hSpect' (i : Fin n) : |eigenvalue u i| ≤ (R/2)/4 := by linarith only [hSpect i]
      refine (norm_deformedShiftSubordinatePole_remote_le hn u ht hR₀ hw' hW'
        (by linarith only [hSmall]) hSpect' j).trans_eq (by ring)
    have hScale := norm_scaled_deformedShiftSubordinateProductTrace_le_of_right_pole hn u ht
      (by positivity : 0 ≤ 4/R) hv hPole
    have hHalf : Real.sqrt t*(4/R) ≤ 1/2 := by
      calc
        _ = (4*Real.sqrt t)/R := by ring
        _ ≤ _ := (div_le_iff₀ hR).mpr (by linarith only [hSmall])
    exact (norm_deformedShiftVarianceContourLog_le_of_scaled_trace_le_half u t v w'
      (hScale.trans hHalf)).trans ((mul_le_mul_of_nonneg_left hScale
        (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring))
  rcases hFar with ⟨hZ,hZY⟩|⟨hW,hWY⟩
  · rw [deformedShiftVarianceContourLog_symm]
    exact hB q p hq₀ hp₀ (half_abs_re_le_on_halfHeight_disk hZ hZY hp)
  · exact hB p q hp₀ hq₀ (half_abs_re_le_on_halfHeight_disk hW hWY hq)

end LevyProbe
