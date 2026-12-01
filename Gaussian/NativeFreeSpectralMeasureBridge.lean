module

public import Gaussian.GOESpectralPoissonAnchors
public import Gaussian.AffinePhysicalTraceModulus
public import Gaussian.DiagonalCharacteristic

/-! The native free trace and the measure-valued trace use the same physical branch. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- At positive height the matrix trace subordination is the exact
probability-measure subordination of its empirical spectral law. -/
theorem freeStieltjes_eq_freeSpectralMeasureStieltjes_empirical
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    freeStieltjes u s E η =
      freeSpectralMeasureStieltjes (empiricalSpectralMeasure u) s ((E : ℂ)+(η : ℂ)*Complex.I) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let m := freeStieltjes u s E η
  let μ := empiricalSpectralMeasure u
  have hz : 0 < z.im := by simpa [z,Complex.mul_im]
  obtain ⟨hm,hFix⟩ := freeStieltjes_isSubordination hn u (E := E) hs hη
  have hW : ((E+s*m.re : ℝ):ℂ)+((η+s*m.im : ℝ):ℂ)*Complex.I = z+(s : ℂ)*m := by
    apply Complex.ext
    · simp [z,Complex.mul_re]
    · simp [z,Complex.mul_im]
  have hM : spectralMeasureStieltjes μ (z+(s : ℂ)*m) = m := by
    rw [← hW,spectralMeasureStieltjes_empirical_eq_ascending,
      ← traceResolvent_eq_stieltjesVector_ascendingGOEEigenvalue]
    exact hFix.symm
  exact (spectralMeasure_freeStieltjes_existsUnique μ hs hz).unique ⟨hm,hM⟩
    (freeSpectralMeasureStieltjes_spec μ hs hz)

/-- At an arbitrary positive height, the exact native free trace is
Lipschitz in the variance time with the uniform inverse-cube height rate. -/
theorem norm_freeStieltjes_time_sub_le_inverseHeightCube
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {s t E η : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hη : 0 < η) :
    ‖freeStieltjes u t E η-freeStieltjes u s E η‖ ≤ (t-s)/η^3 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let μ := empiricalSpectralMeasure u
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have h := norm_affineFreeSpectralMeasureStieltjes_sub_le_of_time_le μ measurable_id
    measurable_const (D := 0) le_rfl (ae_of_all _ fun _ => (by norm_num : |(0 : ℝ)| ≤ 0))
    (hz.symm ▸ hη) (a := 0) (b := 0) hs hst
  have he : affineSpectralPosition (id : ℝ → ℝ) (fun _ => 0) 0 = id := by
    funext x
    simp [affineSpectralPosition]
  simp only [he,Measure.map_id,zero_mul,add_zero,hz] at h
  rw [freeStieltjes_eq_freeSpectralMeasureStieltjes_empirical hn u (hs.trans hst) hη,
    freeStieltjes_eq_freeSpectralMeasureStieltjes_empirical hn u hs hη,norm_sub_rev]
  exact h.trans_eq (by ring)

end LevyProbe
