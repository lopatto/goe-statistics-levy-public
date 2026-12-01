module

public import Gaussian.SchurFluctuationAveragingResponse
public import Gaussian.DeformedShiftFreeStieltjes
import Local.BulkSpectralVariation

/-! The same signed Schur expansion is stable at unrestricted real energies
once the spectral height is larger than the square root of the variance time.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private theorem inversePole_norm_le_inv_of_height {n : ℕ} (d : Fin n → ℝ)
    {w : ℂ} {a : ℝ} (ha : 0 < a) (hw : a ≤ w.im) (i : Fin n) :
    ‖inversePole d w i‖ ≤ a⁻¹ := by
  have hw₀ := ha.trans_le hw
  have h := Complex.abs_im_le_norm ((d i : ℂ)-w)
  rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hw₀] at h
  rw [inversePole,norm_inv]
  exact inv_anti₀ ha (hw.trans h)

/-- (A.12) at high height uses the same signed Schur average and its
quadratic remainder, with deterministic height-only stability and no
initial spectral lower-density requirement. -/
theorem norm_deformedTrace_sub_freeStieltjes_le_of_large_height
    {n : ℕ} (hn : 0 < n) (u y : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hsA : s ≤ a^2/4)
    {B : ℝ} (hB : 0 ≤ B) (hSchur : ∀ i, ‖deformedDiagonalSchurError u y s i E a‖ ≤ B) :
    let w := subordinatePoint u s E a
    let d := fun i => symmetricFill u i i
    ‖traceResolvent y E a-freeStieltjes u s E a‖ ≤
      2*‖∑ i, (inversePole d w i)^2/(n : ℂ)*deformedDiagonalSchurError u y s i E a‖ +
        4*B^2/a^3 := by
  intro w d
  let m := freeStieltjes u s E a
  let Q := traceResolvent y E a-m
  let e (i : Fin n) := deformedDiagonalSchurError u y s i E a
  let v (i : Fin n) := (s : ℂ)*Q-e i
  let P (i : Fin n) := inversePole d w i
  let A := ∑ i, (P i)^2/(n : ℂ)*e i
  let R := (∑ i, (v i)^2*diagonalResolvent y i E a*(P i)^2)/(n : ℂ)
  let J := (s : ℂ)*((∑ i, (P i)^2)/(n : ℂ))
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw : a ≤ w.im := by
    change _ ≤ (subordinatePoint u s E a).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs (freeStieltjes_isSubordination hn u hs ha).1.le)
  have hP i : ‖P i‖ ≤ a⁻¹ := inversePole_norm_le_inv_of_height d ha hw i
  have hFix : stieltjesVector d w = m := (stieltjesVector_diagonal_subordinatePoint hn u hu hs ha).2
  have hEq : characteristicSlope d s w*Q = -A+R :=
    deformedTrace_secondOrderResponse_eq u y ha m (ha.trans_le hw) hFix
  have hOne : characteristicSlope d s w = 1-J := by
    simp only [characteristicSlope,J,P,Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have hJ : ‖J‖ ≤ s/a^2 := by
    rw [show ‖J‖ = s*(‖∑ i, (P i)^2‖/(n : ℝ)) by
      simp only [J,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hs,Complex.norm_natCast]]
    calc
      _ ≤ s*((∑ i : Fin n, (a⁻¹)^2)/(n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hN.le) hs
        exact Finset.sum_le_sum fun i _ => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hP i) 2
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp [hN.ne',ha.ne']
  have hJ' : ‖J‖ ≤ 1/4 := hJ.trans ((div_le_iff₀ (sq_pos_of_pos ha)).2 (by linarith))
  have hSlope : 3/4 ≤ ‖characteristicSlope d s w‖ := by
    rw [hOne]
    have h := norm_add_le ((1:ℂ)-J) J
    rw [sub_add_cancel,norm_one] at h
    linarith only [h,hJ']
  have hQ : ‖Q‖ ≤ 2/a := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_traceResolvent_le_inv_height hn y E a ha)
      (freeStieltjes_norm_le_inv_height hn u hs ha)).trans_eq ?_)
    ring
  have hTerm (i : Fin n) :
      ‖(v i)^2*diagonalResolvent y i E a*(P i)^2‖ ≤ (2*s^2*‖Q‖^2+2*B^2)/a^3 := by
    have hv : ‖v i‖ ≤ s*‖Q‖+B := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hSchur i))
      rw [norm_mul,Complex.norm_of_nonneg hs]
    have hv₂ : ‖v i‖^2 ≤ 2*s^2*‖Q‖^2+2*B^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans (by
        nlinarith only [sq_nonneg (s*‖Q‖-B)])
    have hf := norm_diagonalResolvent_le_inv y i E a ha
    have hp₂ := pow_le_pow_left₀ (norm_nonneg _) (hP i) 2
    rw [norm_mul,norm_mul,norm_pow,norm_pow]
    refine (mul_le_mul (mul_le_mul hv₂ hf (norm_nonneg _) (by positivity))
      hp₂ (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp [ha.ne']
    <;> ring
  have hR : ‖R‖ ≤ (2*s^2*‖Q‖^2+2*B^2)/a^3 := by
    rw [show ‖R‖ = ‖∑ i, (v i)^2*diagonalResolvent y i E a*(P i)^2‖/(n : ℝ) by
      simp only [R,norm_div,Complex.norm_natCast]]
    refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hTerm i))
      hN.le).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel_left₀ _ hN.ne']
  have hSS : s^2 ≤ (a^2/4)^2 := pow_le_pow_left₀ hs hsA 2
  have hR' : ‖R‖ ≤ ‖Q‖/4+2*B^2/a^3 := by
    refine hR.trans ?_
    rw [add_div]
    apply add_le_add _ (le_refl _)
    have hFirst : 2*s^2*‖Q‖^2 ≤ 4*s^2*‖Q‖/a := by
      calc
        _ = (2*s^2*‖Q‖)*‖Q‖ := by ring
        _ ≤ (2*s^2*‖Q‖)*(2/a) := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = _ := by ring
    apply (div_le_iff₀ (pow_pos ha 3)).2
    refine hFirst.trans ?_
    calc
      _ = s^2*(4*‖Q‖/a) := by ring
      _ ≤ (a^2/4)^2*(4*‖Q‖/a) := mul_le_mul_of_nonneg_right hSS (by positivity)
      _ = _ := by field_simp [ha.ne']
  have hBound : (3/4)*‖Q‖ ≤ ‖A‖+‖R‖ := by
    have h := norm_add_le (-A) R
    rw [norm_neg,← hEq,norm_mul] at h
    exact (mul_le_mul_of_nonneg_right hSlope (norm_nonneg _)).trans h
  change ‖Q‖ ≤ 2*‖A‖+4*B^2/a^3
  rw [show 4*B^2/a^3 = 2*(2*B^2/a^3) by ring]
  linarith only [hBound,hR']

end LevyProbe
