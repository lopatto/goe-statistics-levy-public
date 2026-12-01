module

public import Limiting.NevanlinnaNormalization
public import Limiting.ScalarHolomorphic
public import Limiting.StieltjesAsymptotic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The limiting scalar transform is the Stieltjes transform of a probability measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `stieltjespsi`: the scalar formula represents a probability Stieltjes transform. -/
theorem exists_probabilityMeasure_stieltjes {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ z : ℂ, 0 < z.im →
      stieltjes α z = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ := by
  exact exists_probabilityMeasure_eq_resolventIntegral
    (fun z hz => (differentiableAt_stieltjes hα hα₂ hz).differentiableWithinAt)
    (fun _ hz => (im_stieltjes_pos hα hα₂ hz).le)
    (fun _ hz => norm_stieltjes_le_inv_height hα hα₂ hz)
    (tendsto_height_mul_im_stieltjes hα hα₂)

private theorem resolvent_inverse_height_bound {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ hz
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] using
    Complex.abs_im_le_norm ((x : ℂ) - z)

/-- The resolvent kernel changes by at most the spectral displacement
divided by the product of the two heights. -/
theorem norm_stieltjes_kernel_sub_le (x : ℝ) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖((x : ℂ)-z)⁻¹ - ((x : ℂ)-w)⁻¹‖ ≤ ‖z-w‖/(z.im*w.im) := by
  let R (v : ℂ) := ((x : ℂ)-v)⁻¹
  change ‖R z-R w‖ ≤ _
  have hNe (v : ℂ) (hv : 0 < v.im) : (x : ℂ) - v ≠ 0 := by
    intro heq
    have him := congrArg Complex.im heq
    simp at him
    exact hv.ne' him
  have heq : R z - R w = (z - w) * R z * R w := by
    unfold R
    field_simp [hNe z hz, hNe w hw]
    ring
  rw [heq, norm_mul, norm_mul, div_eq_mul_inv, mul_inv]
  have hzInv := resolvent_inverse_height_bound hz x
  have hwInv := resolvent_inverse_height_bound hw x
  calc
    ‖z - w‖ * ‖R z‖ * ‖R w‖ ≤ ‖z - w‖ * z.im⁻¹ * w.im⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hzInv (norm_nonneg _)) hwInv
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hz.le))
    _ = ‖z - w‖ * (z.im⁻¹ * w.im⁻¹) := by ring

/-- `localz1z0`: the standard resolvent-continuity estimate for the limiting scalar transform. -/
theorem norm_stieltjes_sub_le {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖stieltjes α z - stieltjes α w‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  obtain ⟨μ, hμ, hRep⟩ := exists_probabilityMeasure_stieltjes hα hα₂
  let : IsProbabilityMeasure μ := hμ
  let R (v : ℂ) (x : ℝ) := ((x : ℂ) - v)⁻¹
  have hI (v : ℂ) (hv : 0 < v.im) : Integrable (R v) μ := by
    have hm : Measurable (R v) := by unfold R; fun_prop
    exact (integrable_const _).mono' hm.aestronglyMeasurable (ae_of_all _ (resolvent_inverse_height_bound hv))
  rw [hRep z hz, hRep w hw]
  change ‖(∫ x, R z x ∂μ) - ∫ x, R w x ∂μ‖ ≤ _
  rw [← integral_sub (hI z hz) (hI w hw)]
  have h (x : ℝ) : ‖R z x - R w x‖ ≤ ‖z - w‖ / (z.im * w.im) :=
    norm_stieltjes_kernel_sub_le x hz hw
  simpa using (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ h))

end LevyProbe
