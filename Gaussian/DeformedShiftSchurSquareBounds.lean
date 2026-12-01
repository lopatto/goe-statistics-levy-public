module

public import Gaussian.DeformedShiftSchurConditioning
public import Local.SmallSeedFrobenius
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-! The Frobenius size of the squared cavity-resolvent coefficient.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace LevyProbe

/-- The true principal-minor resolvent has the same reciprocal-height
operator bound as the full resolvent. -/
theorem opNorm_minorResolvent_le_inv_height {n : ℕ} (w : UpperEntries n)
    (i : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖minorResolvent w i E η‖ ≤ η⁻¹ := by
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  have hz : z.im = η := by simp [z, Complex.mul_im]
  have h := ((complexifiedMatrix_isHermitian w).submatrix e).l2_opNorm_inv_sub_smul_one_le
    (show RCLike.im z ≠ 0 by change z.im ≠ 0; rw [hz]; exact hη.ne')
  change ‖minorResolvent w i E η‖ ≤ |z.im|⁻¹ at h
  simpa only [hz, abs_of_pos hη] using h

/-- The Frobenius norm squared of the squared minor resolvent loses two
height powers beyond the Ward identity. This is the scale in (6.33). -/
theorem squaredFrobenius_minorResolvent_square_le_im_trace
    {n : ℕ} (w : UpperEntries n) (i : Fin n) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    squaredFrobenius (minorResolvent w i E η * minorResolvent w i E η) ≤
      (minorResolvent w i E η).trace.im * η⁻¹^3 := by
  let G := minorResolvent w i E η
  have hWard : squaredFrobenius G = G.trace.im / η :=
    minorResolvent_sum_norm_sq_eq_trace_im_div_height w i E η hη.ne'
  have hCap : ‖G‖ ^ 2 ≤ η⁻¹ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (opNorm_minorResolvent_le_inv_height w i E hη) _
  calc
    _ ≤ ‖G‖^2 * squaredFrobenius G := squaredFrobenius_mul_left G G
    _ ≤ η⁻¹^2 * squaredFrobenius G :=
      mul_le_mul_of_nonneg_right hCap (squaredFrobenius_nonneg G)
    _ = _ := by rw [hWard, div_eq_mul_inv]; ring

end LevyProbe
