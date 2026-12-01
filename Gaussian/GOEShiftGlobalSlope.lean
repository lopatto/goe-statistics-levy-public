module

public import Gaussian.GOEShiftSemicircleQuadratic

/-! Loop stability at all real energies, including near the GOE edges. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- Exact factorization of the squared GOE loop slope into spectral-edge
distances. -/
theorem norm_goeSemicircleSlope_sq_eq (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    let z : ℂ := (E : ℂ) + (η : ℂ)*Complex.I
    ‖z + 2 * goeSemicircleStieltjes E η‖ ^ 2 = ‖z-2‖ * ‖z+2‖ := by
  intro z
  let m := goeSemicircleStieltjes E η
  have hr : 1+z*m+m^2=0 := goeSemicircleStieltjes_quadratic E hη
  have hSq : (z+2*m)^2 = (z-2)*(z+2) := by linear_combination 4 * hr
  change ‖z+2*m‖^2 = _
  rw [← norm_pow, hSq, norm_mul]

/-- Separation of the real energy from both edges provides a uniform
nonzero lower bound on the slope. -/
theorem le_norm_goeSemicircleSlope_of_edge_separation (E : ℝ) {η : ℝ} (hη : η ≠ 0)
    {d : ℝ} (hd₀ : 0 ≤ d) (hL : d ≤ |E-2|) (hR : d ≤ |E+2|) :
    ‖(E : ℂ) + (η : ℂ)*Complex.I + 2 * goeSemicircleStieltjes E η‖ ≥ d := by
  let z : ℂ := (E : ℂ) + (η : ℂ)*Complex.I
  let b := z+2*goeSemicircleStieltjes E η
  have hA : d ≤ ‖z-2‖ := hL.trans (by simpa [z, Complex.mul_re] using
    (Complex.abs_re_le_norm (z-2)))
  have hB : d ≤ ‖z+2‖ := hR.trans (by simpa [z, Complex.mul_re] using
    (Complex.abs_re_le_norm (z+2)))
  have hSq : ‖b‖ ^ 2 = ‖z-2‖ * ‖z+2‖ := norm_goeSemicircleSlope_sq_eq E hη
  have hProd := mul_le_mul hA hB hd₀ (norm_nonneg _)
  nlinarith only [hSq, hProd, norm_nonneg b]

/-- At any real energy the slope is bounded below by the square root of
twice the height, including energies at the two limiting edges. -/
theorem sqrt_two_mul_abs_height_le_norm_goeSemicircleSlope
    (E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Real.sqrt (2 * |η|) ≤
      ‖(E : ℂ) + (η : ℂ)*Complex.I + 2 * goeSemicircleStieltjes E η‖ := by
  let z : ℂ := (E : ℂ) + (η : ℂ)*Complex.I
  let b := z+2*goeSemicircleStieltjes E η
  have hA : |η| ≤ ‖z-2‖ := by simpa [z, Complex.mul_im] using Complex.abs_im_le_norm (z-2)
  have hB : |η| ≤ ‖z+2‖ := by simpa [z, Complex.mul_im] using Complex.abs_im_le_norm (z+2)
  have hSum : (4 : ℝ) ≤ ‖z-2‖ + ‖z+2‖ := by
    have h := norm_sub_le (z-2) (z+2)
    rw [show (z-2)-(z+2) = (-4 : ℂ) by ring] at h
    simpa only [norm_neg, Complex.norm_ofNat] using h
  have hPr : 2 * |η| ≤ ‖z-2‖ * ‖z+2‖ := by
    rcases le_or_gt 2 ‖z-2‖ with h | h
    · exact mul_le_mul h hB (abs_nonneg _) (norm_nonneg _)
    · rw [mul_comm 2]
      exact mul_le_mul hA (by linarith only [hSum, h]) zero_le_two (norm_nonneg _)
  have hSq : ‖b‖ ^ 2 = ‖z-2‖ * ‖z+2‖ := norm_goeSemicircleSlope_sq_eq E hη
  change Real.sqrt (2 * |η|) ≤ ‖b‖
  exact (Real.sqrt_le_iff).2 ⟨norm_nonneg _, by rwa [hSq]⟩

end LevyProbe
