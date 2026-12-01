module

public import Gaussian.TimeFreeCharacteristicDerivative
public import Gaussian.SpectralMeasureStieltjes

/-! Cubic inverse-pole averages for the second derivative of the free density. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The normalized cubic inverse-pole moment. -/
def inversePoleCubeAverage (v : ι → ℝ) (w : ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹*∑ i, (inversePole v w i)^3

omit [Fintype ι] [Nonempty ι] in
theorem hasDerivAt_inversePole_complex (v : ι → ℝ) (i : ι) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun w => inversePole v w i) ((inversePole v w i)^2) w := by
  have hP : HasDerivAt (fun w : ℂ => (v i : ℂ)-w) (-1 : ℂ) w :=
    (hasDerivAt_id w).const_sub _
  have h := hP.inv (pole_sub_ne_zero_of_im_pos hw (v i))
  have he : (fun w : ℂ => (v i : ℂ)-w)⁻¹ = fun w => inversePole v w i := by
    funext w
    rfl
  rw [he] at h
  simpa only [inversePole,neg_neg,one_div,inv_pow] using h

omit [Nonempty ι] in
/-- At positive internal height the squared inverse-pole average
differentiates to twice its cubic average. -/
theorem hasDerivAt_inversePoleProductAverage_diag (v : ι → ℝ) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun q => inversePoleProductAverage v q q) (2*inversePoleCubeAverage v w) w := by
  have h (i : ι) : HasDerivAt (fun q => inversePole v q i*inversePole v q i)
      (2*(inversePole v w i)^3) w := by
    have hp := hasDerivAt_inversePole_complex v i hw
    convert hp.mul hp using 1
    ring
  have hS := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).const_mul
    (Fintype.card ι : ℂ)⁻¹
  convert hS using 1
  · rfl
  unfold inversePoleCubeAverage
  rw [← Finset.mul_sum]
  ring

omit [Nonempty ι] in
/-- The cubic moment costs one internal-height factor relative to the
squared-modulus identity. -/
theorem norm_inversePoleCubeAverage_le_im_div_sq (v : ι → ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖inversePoleCubeAverage v w‖ ≤ (stieltjesVector v w).im/w.im^2 := by
  have hSq : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖inversePole v w i‖^2 =
      (stieltjesVector v w).im/w.im := by
    rw [stieltjesVector_im]
    have h (i : ι) : w.im/Complex.normSq ((v i : ℂ)-w) =
        w.im*‖inversePole v w i‖^2 := by
      rw [Complex.sq_norm,inversePole,map_inv₀,div_eq_mul_inv]
    simp_rw [h,← Finset.mul_sum]
    field_simp [hw.ne']
  have hAbs (i : ι) : ‖inversePole v w i‖ ≤ w.im⁻¹ :=
    norm_spectralCauchyKernel_le_inv_height hw (v i)
  unfold inversePoleCubeAverage
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [norm_pow]
  calc
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, w.im⁻¹*‖inversePole v w i‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (hAbs i) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, mul_left_comm, hSq]
      field_simp [hw.ne']

end LevyProbe
