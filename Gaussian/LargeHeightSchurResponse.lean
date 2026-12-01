module

public import Gaussian.SchurFluctuationAveragingResponse
import Comparison.ResolventHeight
import Mathlib.Algebra.Order.Chebyshev

/-! A global Schur response in the stable large-height region. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- In the stable regime `s ≤ η²/2`, the signed Schur expansion controls
the actual trace on every realization. The only nonlinear contribution is
an explicit average of squared diagonal Schur errors. -/
theorem norm_traceResponse_le_largeHeight_schurError {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hsη : s ≤ η^2/2) :
    let w := subordinatePoint u s E η
    let p := inversePole (fun i => symmetricFill u i i) w
    let e := fun i => deformedDiagonalSchurError u y s i E η
    ‖traceResolvent y E η-freeStieltjes u s E η‖ ≤
      2*‖∑ i, (p i)^2/(n : ℂ)*e i‖ +
        8*((∑ i, ‖e i‖^2)/(n : ℝ))/η^3 := by
  intro w p e
  let d := fun i => symmetricFill u i i
  let m := freeStieltjes u s E η
  let Δ := traceResolvent y E η-m
  let v := fun i => (s : ℂ)*Δ-e i
  let f := fun i => diagonalResolvent y i E η
  let c := fun i : Fin n => ‖e i‖
  let a := (∑ i, c i)/(n : ℝ)
  let Q := ∑ i, (p i)^2/(n : ℂ)*e i
  let R := (∑ i, (v i)^2*f i*(p i)^2)/(n : ℂ)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hw,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs hη
  have hwη : η ≤ w.im := by
    change η ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs
      (freeStieltjes_isSubordination hn u hs hη).1.le)
  have hDen (i : Fin n) : η ≤ ‖(d i : ℂ)-w‖ := by
    have h := Complex.abs_im_le_norm ((d i : ℂ)-w)
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw] at h
    exact hwη.trans h
  have hP (i : Fin n) : ‖p i‖ ≤ η⁻¹ := by
    change ‖((d i : ℂ)-w)⁻¹‖ ≤ _
    rw [norm_inv]
    exact inv_anti₀ hη (hDen i)
  have hPden (i : Fin n) : (d i : ℂ)-w ≠ 0 := norm_pos_iff.mp (hη.trans_le (hDen i))
  have hF (i : Fin n) : ‖f i‖ ≤ η⁻¹ := norm_resolventEntry_le_inv_height y i i E hη
  have hfne (i : Fin n) : f i ≠ 0 := by
    have hi : 0 < (f i).im := diagonalResolvent_im_pos y i E η hη
    intro h
    rw [h, Complex.zero_im] at hi
    exact (lt_irrefl _ hi)
  have hPInv (i : Fin n) : (p i)⁻¹ = (d i : ℂ)-w := by
    change (((d i : ℂ)-w)⁻¹)⁻¹ = _
    rw [inv_inv]
  have hInv (i : Fin n) : (f i)⁻¹ = (p i)⁻¹ - v i := by
    rw [hPInv i, inv_diagonalResolvent_eq_fullTrace_add_deformedError u y s i E η hη.ne']
    unfold w subordinatePoint v Δ m e d
    ring
  have hpne (i : Fin n) : p i ≠ 0 := inv_ne_zero (hPden i)
  have hDiff (i : Fin n) : f i-p i = f i*p i*v i := by
    calc
      _ = f i*p i*((p i)⁻¹-(f i)⁻¹) := by
        field_simp [hpne i,hfne i]
        <;> ring
      _ = _ := by rw [hInv i, sub_sub_cancel]
  have hV (i : Fin n) : ‖v i‖ ≤ s*‖Δ‖+c i := by
    unfold v c
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,Complex.norm_of_nonneg hs])
  have hDeltaEq : Δ = (∑ i, (f i-p i))/(n : ℂ) := by
    have hpEq : (∑ i, p i)/(n : ℂ) = m := by
      change (∑ i, p i)/(n : ℂ) = freeStieltjes u s E η
      rw [← hFix]
      unfold stieltjesVector p inversePole
      rw [Fintype.card_fin]
      ring
    rw [Finset.sum_sub_distrib,sub_div,hpEq]
    rfl
  have hC : ‖Δ‖ ≤ (s*‖Δ‖+a)/η^2 := by
    conv_lhs => rw [hDeltaEq,norm_div,Complex.norm_natCast]
    calc
      _ ≤ (∑ i, ‖f i-p i‖)/(n : ℝ) :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) hN.le
      _ ≤ (∑ i, (s*‖Δ‖+c i)/η^2)/(n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hN.le
        apply Finset.sum_le_sum
        intro i _
        rw [hDiff i,norm_mul,norm_mul]
        refine (mul_le_mul (mul_le_mul (hF i) (hP i) (norm_nonneg _) (by positivity))
          (hV i) (norm_nonneg _) (by positivity)).trans_eq ?_
        ring
      _ = _ := by
        rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        unfold a
        field_simp [hN.ne',hη.ne']
        <;> ring
  have hDs : s*‖Δ‖ ≤ a := by
    have h₁ := (le_div_iff₀ (sq_pos_of_pos hη)).mp hC
    have h₂ := mul_le_mul_of_nonneg_right hsη (norm_nonneg Δ)
    linarith only [h₁,h₂]
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := c)
  rw [Finset.card_univ,Fintype.card_fin] at hCS
  have haSq : (n : ℝ)*a^2 ≤ ∑ i, (c i)^2 := by
    have he : (n : ℝ)*a^2 = (∑ i, c i)^2/(n : ℝ) := by
      unfold a
      field_simp [hN.ne']
    rw [he,div_le_iff₀ hN,mul_comm]
    exact hCS
  have hVSq : (∑ i, ‖v i‖^2) ≤ 4*∑ i, (c i)^2 := by
    have hvSq (i : Fin n) : ‖v i‖^2 ≤ 2*(a^2+(c i)^2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) ((hV i).trans (add_le_add hDs le_rfl)) 2).trans ?_
      nlinarith only [sq_nonneg (a-c i)]
    calc
      _ ≤ ∑ i, 2*(a^2+(c i)^2) := Finset.sum_le_sum fun i _ => hvSq i
      _ = 2*((n : ℝ)*a^2+∑ i, (c i)^2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := by linarith only [haSq]
  have hR : ‖R‖ ≤ 4*((∑ i, (c i)^2)/(n : ℝ))/η^3 := by
    unfold R
    rw [norm_div,Complex.norm_natCast]
    calc
      _ ≤ (∑ i, ‖(v i)^2*f i*(p i)^2‖)/(n : ℝ) :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) hN.le
      _ ≤ (∑ i, ‖v i‖^2/η^3)/(n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hN.le
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul,norm_mul,norm_pow,norm_pow]
        refine (mul_le_mul
          (mul_le_mul_of_nonneg_left (hF i) (sq_nonneg _))
          (pow_le_pow_left₀ (norm_nonneg _) (hP i) 2)
          (sq_nonneg _) (by positivity)).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [← Finset.sum_div,div_right_comm,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hVSq hN.le) (by positivity)
  have hSlope : (1/2 : ℝ) ≤ ‖characteristicSlope d s w‖ := by
    let T := (s : ℂ)*((∑ i, (p i)^2)/(n : ℂ))
    have hslopeEq : characteristicSlope d s w = 1-T := by
      unfold characteristicSlope T p
      rw [Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast]
      ring
    have hT : ‖T‖ ≤ s/η^2 := by
      unfold T
      rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_of_nonneg hs]
      calc
        _ ≤ s*((∑ i, ‖(p i)^2‖)/(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (norm_sum_le _ _) hN.le) hs
        _ ≤ s*((∑ _i : Fin n, η⁻¹^2)/(n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hs
          apply div_le_div_of_nonneg_right _ hN.le
          apply Finset.sum_le_sum
          intro i _
          exact (norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hP i) 2)
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
            mul_div_cancel_left₀ _ hN.ne']
          ring
    have hT' : ‖T‖ ≤ 1/2 := hT.trans ((div_le_iff₀ (sq_pos_of_pos hη)).2 (by linarith))
    have h := norm_sub_norm_le (1 : ℂ) T
    rw [norm_one,← hslopeEq] at h
    linarith only [h,hT']
  have hEq : characteristicSlope d s w*Δ = -Q+R :=
    deformedTrace_secondOrderResponse_eq u y hη m hw hFix
  have h := (mul_le_mul_of_nonneg_right hSlope (norm_nonneg Δ)).trans_eq (norm_mul _ _).symm
  rw [hEq] at h
  have h' := norm_add_le (-Q) R
  rw [norm_neg] at h'
  change ‖Δ‖ ≤ 2*‖Q‖+8*((∑ i, (c i)^2)/(n : ℝ))/η^3
  calc
    ‖Δ‖ = 2*((1/2 : ℝ)*‖Δ‖) := by ring
    _ ≤ 2*(‖Q‖+4*((∑ i, (c i)^2)/(n : ℝ))/η^3) :=
      mul_le_mul_of_nonneg_left (h.trans (h'.trans (add_le_add le_rfl hR))) (by norm_num)
    _ = _ := by ring

end LevyProbe
