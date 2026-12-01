module

public import Comparison.ResolventVariation
public import Reduction.Contracts
public import Mathlib.Analysis.Matrix.Normed
import Local.Resolvent
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Frobenius

/-! Dimension-sharp Lipschitz control of the normalized resolvent trace. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace LevyProbe

section OperatorNorm

open scoped Matrix.Norms.L2Operator

private theorem opNorm_spectralResolvent_le {n : ℕ} (x : UpperEntries n)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖spectralResolvent x E η‖ ≤ η⁻¹ := by
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  have hEq : spectralResolvent x E η = (complexifiedMatrix x-z • 1)⁻¹ := by
    ext i j
    exact resolventEntry_eq_inv_sub_scalar x i j E η hη.ne'
  have hz : RCLike.im z = η := by simp [z,Complex.mul_im]
  rw [hEq]
  have h := (complexifiedMatrix_isHermitian x).l2_opNorm_inv_sub_smul_one_le
    (z := z) (hz ▸ hη.ne')
  rw [hz,abs_of_pos hη] at h
  exact h

private theorem sum_sq_spectralResolvent_product_le {n : ℕ}
    (x y : UpperEntries n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (∑ i, ∑ j, ‖(spectralResolvent y E η*spectralResolvent x E η) i j‖^2) ≤
      (n : ℝ)*(η⁻¹^2)^2 := by
  let G := spectralResolvent x E η
  let H := spectralResolvent y E η
  have hG := opNorm_spectralResolvent_le x E hη
  have hH := opNorm_spectralResolvent_le y E hη
  have hprod : ‖H*G‖ ≤ η⁻¹^2 := (norm_mul_le H G).trans
    ((mul_le_mul hH hG (norm_nonneg _) (inv_nonneg.mpr hη.le)).trans_eq (by ring))
  have h := Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq (H*G)
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hprod 2)
    (Nat.cast_nonneg _))

end OperatorNorm

open scoped Matrix.Norms.Frobenius

/-- The normalized trace is `1/(√n*η²)`-Lipschitz for the real matrix
Frobenius norm. This uses the two-resolvent identity and the operator norm of
each spectral resolvent. -/
theorem norm_traceResolvent_sub_frobenius_le {n : ℕ} (hn : 0 < n)
    (x y : UpperEntries n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖traceResolvent x E η-traceResolvent y E η‖ ≤
      ‖symmetricFill x-symmetricFill y‖/(Real.sqrt n*η^2) := by
  let G := spectralResolvent x E η
  let H := spectralResolvent y E η
  let D := shiftedMatrix y E η-shiftedMatrix x E η
  let P := H*G
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS := Real.sqrt_pos.mpr hN
  have hD : ‖D‖ = ‖symmetricFill x-symmetricFill y‖ := by
    have heq : D = (symmetricFill y-symmetricFill x).map Complex.ofReal := by
      ext i j
      change shiftedMatrix y E η i j-shiftedMatrix x E η i j =
        (((symmetricFill y-symmetricFill x) i j : ℝ) : ℂ)
      unfold shiftedMatrix
      simp only [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Complex.ofReal_sub]
      ring
    rw [heq,Matrix.frobenius_norm_map_eq _ _ (fun a => Complex.norm_real a),norm_sub_rev]
  have hP : ‖P‖ ≤ Real.sqrt (n : ℝ)*η⁻¹^2 := by
    have hs := Matrix.frobenius_norm_sq_eq_sum_normSq P
    simp only [Complex.normSq_eq_norm_sq] at hs
    have hp : ‖P‖^2 ≤ (n : ℝ)*(η⁻¹^2)^2 :=
      hs.trans_le (sum_sq_spectralResolvent_product_le x y E hη)
    have h := (Real.le_sqrt (norm_nonneg P) (by positivity)).mpr hp
    rwa [Real.sqrt_mul hN.le,Real.sqrt_sq (by positivity : 0 ≤ η⁻¹^2)] at h
  have hTrace : traceResolvent x E η-traceResolvent y E η = (D*P).trace/(n : ℂ) := by
    have hG (u : UpperEntries n) : traceResolvent u E η =
        (spectralResolvent u E η).trace/(n : ℂ) := rfl
    rw [hG x,hG y,← sub_div,← Matrix.trace_sub]
    have hGH : G-H = G*D*H := spectralResolvent_sub x y E E hη hη
    change (G-H).trace/(n : ℂ) = _
    rw [hGH,Matrix.trace_mul_cycle G D H,Matrix.trace_mul_comm (H*G) D]
  have hPair : ‖(D*P).trace‖ ≤ ‖D‖*‖P‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) Dᴴ P
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.frobenius_norm_conjTranspose] at h
    exact h
  rw [hTrace,norm_div,Complex.norm_natCast]
  calc
    _ ≤ (‖D‖*‖P‖)/(n : ℝ) := div_le_div_of_nonneg_right hPair hN.le
    _ ≤ (‖D‖*(Real.sqrt (n : ℝ)*η⁻¹^2))/(n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) hN.le
    _ = _ := by
      rw [← hD]
      field_simp [hN.ne',hS.ne',hη.ne']
      linear_combination ‖D‖ * Real.sq_sqrt hN.le

end LevyProbe
