module

public import Gaussian.DeformedShiftVarianceContourMixedNormalization
public import Gaussian.ShiftHelfferScalar

/-! Exact cancellation of imaginary parts of the two mixed, oppositely
oriented almost-analytic horizontal traces. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The real kernel corresponding to the imaginary correction in the
paired mixed-line Cauchy poles. -/
def deformedShiftVarianceContourPoissonKernel (δ d : ℝ) : ℝ := δ^2/(d^2+δ^2)

theorem deformedShiftVarianceContourPoissonKernel_nonneg (δ d : ℝ) :
    0 ≤ deformedShiftVarianceContourPoissonKernel δ d := by
  unfold deformedShiftVarianceContourPoissonKernel
  positivity

theorem abs_deformedShiftVarianceContourHilbertKernel_le_inv_height
    {δ : ℝ} (hδ : 0 < δ) (d : ℝ) :
    |deformedShiftVarianceContourHilbertKernel δ d| ≤ δ⁻¹ := by
  let u := (d:ℂ)+(δ:ℂ)*Complex.I
  have hu : δ ≤ ‖u‖ := by
    simpa [u,Complex.mul_im,abs_of_pos hδ] using Complex.abs_im_le_norm u
  rw [← re_inv_deformedShiftVarianceContour_physicalPole]
  exact (Complex.abs_re_le_norm u⁻¹).trans (by
    rw [norm_inv]
    exact (inv_le_inv₀ (hδ.trans_le hu) hδ).mpr hu)

theorem re_deformedShiftVarianceContour_mixedWeights
    {f g χ : ℝ → ℝ} {ε x y : ℝ} (hε : 0 < ε)
    (hχ : χ ε = 1) (hχ' : χ (-ε) = 1) :
    let P (δ : ℝ) := (((x-y:ℝ):ℂ)+(δ:ℂ)*Complex.I)⁻¹
    let H := deformedShiftVarianceContourHilbertKernel (2*ε) (x-y)
    let Q := deformedShiftVarianceContourPoissonKernel (2*ε) (x-y)
    (helfferAlmostAnalytic f χ x ε * helfferAlmostAnalytic g χ y (-ε) * P (2*ε) +
      helfferAlmostAnalytic f χ x (-ε) * helfferAlmostAnalytic g χ y ε * P (-(2*ε))).re =
      2*f x*g y*H + 2*ε^2*deriv f x*deriv g y*H +
        (deriv f x*g y-f x*deriv g y)*Q := by
  intro P H Q
  unfold P H Q helfferAlmostAnalytic deformedShiftVarianceContourHilbertKernel
    deformedShiftVarianceContourPoissonKernel
  rw [hχ,hχ']
  simp only [Complex.ofReal_one,one_mul,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.inv_re,
    Complex.inv_im,Complex.add_im,Complex.normSq_apply,Complex.ofReal_neg,
    Complex.neg_re,Complex.neg_im,neg_zero,zero_mul,mul_zero,sub_zero,add_zero,
    zero_add,mul_one,neg_neg,neg_mul_neg]
  rw [show (x-y)^2 = (x-y)*(x-y) by ring,show (2*ε)^2 = (2*ε)*(2*ε) by ring]
  have hD : (x-y)*(x-y)+(2*ε)*(2*ε) ≠ 0 := by
    rw [← pow_two,← pow_two]
    positivity
  field_simp [hD]
  ring

end LevyProbe
