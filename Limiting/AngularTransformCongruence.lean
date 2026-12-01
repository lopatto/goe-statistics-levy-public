module

public import Limiting.AngularProfileExtension
public import Limiting.AngularStablePolar
public import Limiting.StableRowPolarMoment

/-! Both angular transforms depend only on their inputs in the first quadrant. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace LevyProbe

theorem angularRay_re_im_pos {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    0 < (angularRay θ).re ∧ 0 < (angularRay θ).im := by
  constructor
  · rw [angularRay_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  · rw [angularRay_im]
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])

/-- The angular ray at an interior first-quadrant angle belongs to the original arc. -/
def angularRayAsUnitArc {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) : AngularUnitArc :=
  ⟨angularRay θ,(angularRay_re_im_pos hθ).1.le,(angularRay_re_im_pos hθ).2.le,by
    simp [angularRay,Complex.norm_exp,Complex.mul_re]⟩

theorem angularAbsMomentTransform_congr_firstQuadrant {β q : ℝ} {z : ℂ} {f g : ℂ → ℂ}
    (h : ∀ v : ℂ, 0 < v.re → 0 < v.im → f v = g v) :
    angularAbsoluteMomentTransform β q z f = angularAbsoluteMomentTransform β q z g := by
  unfold angularAbsoluteMomentTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hP := angularRay_re_im_pos hθ
  rw [show f (Complex.exp (Complex.I*(θ:ℂ))) = g (Complex.exp (Complex.I*(θ:ℂ))) from h _ hP.1 hP.2]

theorem angularUpsilonTransform_congr_firstQuadrant {β : ℝ} {z u : ℂ} {f g : ℂ → ℂ}
    (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) (h : ∀ v : ℂ, 0 < v.re → 0 < v.im → f v = g v) :
    angularUpsilonTransform β z f u = angularUpsilonTransform β z g u := by
  unfold angularUpsilonTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hP := angularRay_re_im_pos hθ
  let v := angularRay θ + (t:ℂ)*reflectAngle u
  have hv₁ : 0 < v.re := by
    simp only [v,Complex.add_re,Complex.re_ofReal_mul,reflectAngle_re]
    exact add_pos_of_pos_of_nonneg hP.1 (mul_nonneg ht.le hu')
  have hv₂ : 0 < v.im := by
    simp only [v,Complex.add_im,Complex.im_ofReal_mul,reflectAngle_im]
    exact add_pos_of_pos_of_nonneg hP.2 (mul_nonneg ht.le hu)
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    dsimp only [angularUpsilonIntegrand]
    rw [h (angularRay θ) hP.1 hP.2,
      show f (angularRay θ+(t:ℂ)*reflectAngle u) = g (angularRay θ+(t:ℂ)*reflectAngle u) from h v hv₁ hv₂]

end LevyProbe
