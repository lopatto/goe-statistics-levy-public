module

public import Gaussian.DeformedSchurError
public import Gaussian.ClosedCharacteristic

/-! Deterministic weak-law residual from the diagonal Schur errors. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

private theorem norm_inv_sub_inv_eq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a⁻¹-b⁻¹‖ = ‖a-b‖*‖a‖⁻¹*‖b‖⁻¹ := by
  have h : a⁻¹-b⁻¹ = (b-a)*a⁻¹*b⁻¹ := by
    field_simp [ha,hb]
  rw [h,norm_mul,norm_mul,norm_inv,norm_inv,norm_sub_rev b a]

private theorem realPole_norm_ge_im {w : ℂ} (h : 0 < w.im) (d : ℝ) :
    w.im ≤ ‖(d : ℂ)-w‖ := by
  have h' := Complex.abs_im_le_norm ((d : ℂ)-w)
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos h] at h'

private theorem norm_ge_half_of_sub_le_half {a b : ℂ} (h : ‖a-b‖ ≤ ‖b‖/2) :
    ‖b‖/2 ≤ ‖a‖ := by
  have h' := norm_sub_norm_le b a
  rw [norm_sub_rev b a] at h'
  linarith only [h,h']

private theorem inv_norm_le_two_mul_of_half_le {a b : ℂ} (hb : 0 < ‖b‖)
    (h : ‖b‖/2 ≤ ‖a‖) : ‖a‖⁻¹ ≤ 2*‖b‖⁻¹ := by
  refine (inv_anti₀ (half_pos hb) h).trans_eq ?_
  rw [inv_div,div_eq_mul_inv]

/-- The two perturbed pole denominators remain comparable to the original
stable pole. This controls both the residual and the diagonal approximation. -/
private theorem diagonalPole_inverse_bounds {d : ℝ} {w w₀ e : ℂ} (h₀ : 0 < w₀.im)
    (hw : ‖w-w₀‖ ≤ w₀.im/4) (he : ‖e‖ ≤ w₀.im/4) :
    let b := (d : ℂ)-w₀
    let c := (d : ℂ)-w
    let a := c+e
    ‖a⁻¹-c⁻¹‖ ≤ 4*‖e‖*Complex.normSq (b⁻¹) ∧
    ‖a⁻¹-b⁻¹‖ ≤ 2*(‖w-w₀‖+‖e‖)*Complex.normSq (b⁻¹) := by
  intro b c a
  have hb : w₀.im ≤ ‖b‖ := realPole_norm_ge_im h₀ d
  have hb₀ : 0 < ‖b‖ := h₀.trans_le hb
  have hcb : c-b = -(w-w₀) := by unfold c b; ring
  have hab : a-b = -(w-w₀)+e := by unfold a c b; ring
  have hC : ‖c-b‖ ≤ ‖b‖/2 := by
    rw [hcb,norm_neg]
    linarith only [hw,hb,hb₀]
  have hAT : ‖a-b‖ ≤ ‖w-w₀‖+‖e‖ := by
    rw [hab]
    simpa only [norm_neg] using norm_add_le (-(w-w₀)) e
  have hA : ‖a-b‖ ≤ ‖b‖/2 := by linarith only [hAT,hw,he,hb]
  have haHalf := norm_ge_half_of_sub_le_half hA
  have hcHalf := norm_ge_half_of_sub_le_half hC
  have ha : a ≠ 0 := norm_pos_iff.mp ((half_pos hb₀).trans_le haHalf)
  have hc : c ≠ 0 := norm_pos_iff.mp ((half_pos hb₀).trans_le hcHalf)
  have hnorma := inv_norm_le_two_mul_of_half_le hb₀ haHalf
  have hnormc := inv_norm_le_two_mul_of_half_le hb₀ hcHalf
  constructor
  · rw [norm_inv_sub_inv_eq ha hc,show a-c = e from by unfold a; ring]
    calc
      _ ≤ ‖e‖*(2*‖b‖⁻¹)*(2*‖b‖⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorma (norm_nonneg _)) hnormc (by positivity) (by positivity)
      _ = _ := by rw [← Complex.sq_norm,norm_inv]; ring
  · rw [norm_inv_sub_inv_eq ha (norm_pos_iff.mp hb₀)]
    calc
      _ ≤ (‖w-w₀‖+‖e‖)*(2*‖b‖⁻¹)*‖b‖⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hAT hnorma (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [← Complex.sq_norm,norm_inv]; ring

/-- Near the physical characteristic, the actual diagonal Gaussian Schur
errors give a small scalar residual and a relative diagonal-entry approximation. -/
theorem deformedDiagonalTraceResidual_le_average {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) {s E η B : ℝ} (hη : 0 < η)
    (w₀ : ℂ) (h₀ : 0 < w₀.im) :
    let d := fun i => symmetricFill u i i
    let m := traceResolvent y E η
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m
    let e := fun i => deformedDiagonalSchurError u y s i E η
    ‖w-w₀‖ ≤ w₀.im/4 →
    (∀ i, ‖e i‖ ≤ w₀.im/4) → (∀ i, ‖e i‖ ≤ B) →
    ‖m-stieltjesVector d w‖ ≤ (4*B/(n : ℝ))*∑ i, Complex.normSq (inversePole d w₀ i) ∧
      ∀ i, ‖diagonalResolvent y i E η-inversePole d w₀ i‖ ≤
        2*(‖w-w₀‖+‖e i‖)*Complex.normSq (inversePole d w₀ i) := by
  intro d m w e hw he he'
  let f (i : Fin n) := diagonalResolvent y i E η
  let p (i : Fin n) := inversePole d w₀ i
  let q (i : Fin n) := inversePole d w i
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have hEntry (i : Fin n) : f i = ((d i : ℂ)-w+e i)⁻¹ := by
    have he := inv_diagonalResolvent_eq_fullTrace_add_deformedError u y s i E η hη.ne'
    have hEq : (f i)⁻¹ = (d i : ℂ)-w+e i := by
      rw [he]
      change (d i : ℂ)-((E : ℂ)+(η : ℂ)*Complex.I)-(s : ℂ)*m+e i =
        (d i : ℂ)-w+e i
      unfold w
      ring
    rw [← hEq,inv_inv]
  have hTerm (i : Fin n) : ‖f i-q i‖ ≤ 4*B*Complex.normSq (p i) := by
    have h := (diagonalPole_inverse_bounds (d := d i) h₀ hw (he i)).1
    rw [hEntry]
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he' i) (by norm_num))
      (Complex.normSq_nonneg _)
  refine ⟨?_,fun i => ?_⟩
  · have hEq : m-stieltjesVector d w = (∑ i, (f i-q i))/(n : ℂ) := by
      unfold m traceResolvent stieltjesVector q inversePole f
      rw [Fintype.card_fin,Finset.sum_sub_distrib]
      ring
    rw [hEq,norm_div,hnC,Complex.norm_of_nonneg hnR.le]
    calc
      _ ≤ (∑ i : Fin n, ‖f i-q i‖)/(n : ℝ) :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) hnR.le
      _ ≤ (∑ i : Fin n, 4*B*Complex.normSq (p i))/(n : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hTerm i) hnR.le
      _ = _ := by unfold p; rw [← Finset.mul_sum]; ring
  · rw [show diagonalResolvent y i E η = f i by rfl,hEntry]
    exact (diagonalPole_inverse_bounds (d := d i) h₀ hw (he i)).2

/-- The inverse-square average in the residual equals the scaled
characteristic mass, giving the original mass-based residual bound. -/
theorem deformedDiagonalTraceResidual_le {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) {s E η ξ : ℝ} (hη : 0 < η) (hξ : 0 ≤ ξ)
    (w₀ : ℂ) (h₀ : 0 < w₀.im) :
    let d := fun i => symmetricFill u i i
    let m := traceResolvent y E η
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m
    let e := fun i => deformedDiagonalSchurError u y s i E η
    characteristicMass d s w₀ ≤ 1 → ‖w-w₀‖ ≤ w₀.im/4 →
    (∀ i, ‖e i‖ ≤ w₀.im/4) → (∀ i, ‖e i‖ ≤ s*ξ) →
    ‖m-stieltjesVector d w‖ ≤ 4*ξ ∧
      ∀ i, ‖diagonalResolvent y i E η-inversePole d w₀ i‖ ≤
        2*(‖w-w₀‖+‖e i‖)*Complex.normSq (inversePole d w₀ i) := by
  intro d m w e hMass hw he he'
  obtain ⟨hResidual,hDiagonal⟩ :=
    deformedDiagonalTraceResidual_le_average hn u y hη w₀ h₀ hw he he'
  refine ⟨hResidual.trans ?_,hDiagonal⟩
  calc
    _ = 4*ξ*(characteristicMass d s w₀) := by
      unfold characteristicMass
      rw [Fintype.card_fin]
      ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass
        (mul_nonneg (by norm_num) hξ)

end LevyProbe
