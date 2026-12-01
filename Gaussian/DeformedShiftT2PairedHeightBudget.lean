module

public import Gaussian.DeformedShiftT2ClippedHeightBalance

/-! Positive linearity and power costs for the paired contour height integrals. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval BigOperators

namespace LevyProbe

/-- The paired contour height cost preserves pointwise order on the
positive closed height interval. -/
theorem deformedShiftT2PairedHeightBudget_monoOn {B ell q h : ℝ}
    (hB : 0 ≤ B) (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc ell h)) (hg : ContinuousOn g (Icc ell h))
    (hfg : ∀ y ∈ Icc ell h, f y ≤ g y) :
    deformedShiftT2PairedHeightBudget B ell q h f ≤ deformedShiftT2PairedHeightBudget B ell q h g := by
  have hq := hEll.trans_le hEllQ
  have hh := hq.trans_le hQh
  have hLo : [[ell,q]] ⊆ Icc ell h := by rw [uIcc_of_le hEllQ]; exact Icc_subset_Icc_right hQh
  have hHi : [[q,h]] ⊆ Icc ell h := by rw [uIcc_of_le hQh]; exact Icc_subset_Icc_left hEllQ
  unfold deformedShiftT2PairedHeightBudget
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg hB hq.le))
    (mul_le_mul_of_nonneg_left ?_ hB)) (mul_le_mul_of_nonneg_left ?_ hB)
  · exact intervalIntegral.integral_mono_on hEllQ
      (continuousOn_id.mul (hf.mono hLo)).intervalIntegrable
      (continuousOn_id.mul (hg.mono hLo)).intervalIntegrable
      (fun y hy => mul_le_mul_of_nonneg_left (hfg y (Icc_subset_Icc_right hQh hy)) (hEll.le.trans hy.1))
  · exact intervalIntegral.integral_mono_on hQh (hf.mono hHi).intervalIntegrable (hg.mono hHi).intervalIntegrable
      (fun y hy => hfg y (Icc_subset_Icc_left hEllQ hy))
  · exact add_le_add (mul_le_mul_of_nonneg_left (hfg q ⟨hEllQ,hQh⟩) hq.le)
      (mul_le_mul_of_nonneg_left (hfg h ⟨hEllQ.trans hQh,le_rfl⟩) hh.le)

/-- The paired contour height cost is linear on continuous integrands. -/
theorem deformedShiftT2PairedHeightBudget_linear_continuous {B ell q h c d : ℝ}
    (hEllQ : ell ≤ q) (hQh : q ≤ h) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc ell h)) (hg : ContinuousOn g (Icc ell h)) :
    deformedShiftT2PairedHeightBudget B ell q h (fun y => c*f y+d*g y) =
      c*deformedShiftT2PairedHeightBudget B ell q h f+d*deformedShiftT2PairedHeightBudget B ell q h g := by
  have hLo : [[ell,q]] ⊆ Icc ell h := by rw [uIcc_of_le hEllQ]; exact Icc_subset_Icc_right hQh
  have hHi : [[q,h]] ⊆ Icc ell h := by rw [uIcc_of_le hQh]; exact Icc_subset_Icc_left hEllQ
  have hfL : IntervalIntegrable (fun y => y*f y) volume ell q :=
    (continuousOn_id.mul (hf.mono hLo)).intervalIntegrable
  have hgL : IntervalIntegrable (fun y => y*g y) volume ell q :=
    (continuousOn_id.mul (hg.mono hLo)).intervalIntegrable
  have he : (∫ y in ell..q, y*(c*f y+d*g y)) = c*(∫ y in ell..q, y*f y)+d*(∫ y in ell..q, y*g y) := by
    rw [intervalIntegral.integral_congr (g:=fun y => c*(y*f y)+d*(y*g y)) (fun _ _ => by ring),
      intervalIntegral.integral_add (hfL.const_mul c) (hgL.const_mul d),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold deformedShiftT2PairedHeightBudget
  rw [he,intervalIntegral.integral_add ((hf.mono hHi).intervalIntegrable.const_mul c)
    ((hg.mono hHi).intervalIntegrable.const_mul d),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

/-- The basic inverse-height costs contain exactly the logarithmic term,
the split inverse square root, and the two stronger inverse powers. -/
theorem deformedShiftT2PairedHeightBudget_inverse_powers {B ell q h : ℝ}
    (hB : 0 ≤ B) (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQh : q ≤ h) :
    let J := deformedShiftT2PairedHeightBudget B ell q h
    let L := 1+Real.log (h/ell)
    J (fun y => y⁻¹) ≤ 6*B*L ∧
    J (fun y => (y*Real.sqrt y)⁻¹) ≤ 6*B*(Real.sqrt q)⁻¹*L ∧
    J (fun y => (y^2)⁻¹) ≤ 6*B*q⁻¹*L ∧
    J (fun y => (y^2*Real.sqrt y)⁻¹) ≤ 6*B*q⁻¹*(Real.sqrt ell)⁻¹*L := by
  intro J L
  have hq := hEll.trans_le hEllQ
  have hh := hq.trans_le hQh
  have hLog : 0 ≤ Real.log (h/ell) := Real.log_nonneg ((one_le_div₀ hEll).mpr (hEllQ.trans hQh))
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hLog]
  have hLogL : Real.log (q/ell) ≤ Real.log (h/ell) :=
    Real.log_le_log (div_pos hq hEll) (div_le_div_of_nonneg_right hQh hEll.le)
  have hLogH : Real.log (h/q) ≤ Real.log (h/ell) :=
    Real.log_le_log (div_pos hh hq) (div_le_div_of_nonneg_left hh.le hEll hEllQ)
  have hBase (f : ℝ → ℝ) : J f = B*((1/q)*(∫ y in ell..q, y*f y)+
      ((∫ y in q..h, f y)+q*f q+h*f h)) := by unfold J deformedShiftT2PairedHeightBudget; ring
  have hEq {f g : ℝ → ℝ} (hfg : ∀ y, 0 < y → f y = g y) : J f = J g := by
    rw [hBase,hBase]
    have h1 : (∫ y in ell..q, y*f y) = ∫ y in ell..q, y*g y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hEllQ] at hy
      change y*f y = y*g y
      rw [hfg y (hEll.trans_le hy.1)]
    have h2 : (∫ y in q..h, f y) = ∫ y in q..h, g y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hQh] at hy
      exact hfg y (hq.trans_le hy.1)
    rw [h1,h2,hfg q hq,hfg h hh]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hEq (g:=deformedShiftT1HeightEnvelope 0 0 1) (by intro y hy; simp [deformedShiftT1HeightEnvelope]),hBase]
    have hLo := deformedShiftT1_lower_height_balance (U:=0) (V:=0) (W:=1) hEll hEllQ le_rfl zero_le_one
    have hHi := deformedShiftT1_upper_height_balance (U:=0) (V:=0) (W:=1) hq hQh le_rfl le_rfl
    refine (mul_le_mul_of_nonneg_left (add_le_add hLo hHi) hB).trans ?_
    have hAux : 1+(Real.log (h/q)+2) ≤ 6*L := by dsimp [L]; linarith only [hLog,hLogH]
    simpa only [zero_mul,mul_zero,zero_div,zero_add,mul_one] using
      (mul_le_mul_of_nonneg_left hAux hB).trans_eq (show B*(6*L)=6*B*L by ring)
  · have hShape (y : ℝ) (hy : 0 < y) : (y*Real.sqrt y)⁻¹ = deformedShiftT1HeightEnvelope 1 0 0 y := by
      unfold deformedShiftT1HeightEnvelope
      rw [one_mul,zero_mul,zero_mul,add_zero,add_zero,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,
        show y^3 = y^2*y by ring,Real.sqrt_mul (sq_nonneg y),Real.sqrt_sq hy.le,one_div]
    rw [hEq hShape,hBase]
    have hLo := deformedShiftT1_lower_height_balance (U:=1) (V:=0) (W:=0) hEll hEllQ zero_le_one le_rfl
    have hHi := deformedShiftT1_upper_height_balance (U:=1) (V:=0) (W:=0) hq hQh zero_le_one le_rfl
    refine (mul_le_mul_of_nonneg_left (add_le_add hLo hHi) hB).trans ?_
    have h₀ : 0 ≤ (Real.sqrt q)⁻¹ := by positivity
    have h1 : 6*(Real.sqrt q)⁻¹ ≤ 6*(Real.sqrt q)⁻¹*L := le_mul_of_one_le_right (by positivity) hL
    exact (mul_le_mul_of_nonneg_left (show _ ≤ 6*(Real.sqrt q)⁻¹ by simp only [mul_one,zero_mul,zero_div,add_zero]; ring_nf; exact le_rfl) hB).trans
      ((mul_le_mul_of_nonneg_left h1 hB).trans_eq (by ring))
  · rw [hEq (g:=deformedShiftT1HeightEnvelope 0 1 0) (by intro y hy; simp [deformedShiftT1HeightEnvelope,inv_pow]),hBase]
    have hLo := deformedShiftT1_lower_height_balance (U:=0) (V:=1) (W:=0) hEll hEllQ le_rfl le_rfl
    have hHi := deformedShiftT1_upper_height_balance (U:=0) (V:=1) (W:=0) hq hQh le_rfl zero_le_one
    refine (mul_le_mul_of_nonneg_left (add_le_add hLo hHi) hB).trans ?_
    have haux : Real.log (q/ell)+3 ≤ 6*L := by dsimp [L]; linarith only [hLog,hLogL]
    have he : 2*0/Real.sqrt q+1/q*Real.log (q/ell)+0+(4*0/Real.sqrt q+3*1/q+(Real.log (h/q)+2)*0) =
        q⁻¹*(Real.log (q/ell)+3) := by simp only [div_eq_mul_inv]; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haux (by positivity)) hB).trans_eq (by ring)
  · have hShape {y : ℝ} (hy : 0 < y) : (y^2*Real.sqrt y)⁻¹ = deformedShiftT2InnerHeightEnvelope 0 0 1 y := by
      rw [deformedShiftT2InnerHeightEnvelope_eq 0 0 1 hy,zero_mul,zero_mul,zero_add,zero_add,one_mul,
        show (5:ℝ)/2=(2:ℝ)+1/2 by norm_num,Real.rpow_add hy,Real.rpow_two,← Real.sqrt_eq_rpow]
    rw [hEq (fun _ hy => hShape hy),hBase]
    have hLo := deformedShiftT2_inner_lower_height_balance (U:=0) (V:=0) (R:=1) hEll hEllQ le_rfl zero_le_one
    have hHi := deformedShiftT2_inner_upper_height_balance (U:=0) (V:=0) (R:=1) hEll hEllQ hQh le_rfl zero_le_one
    refine (mul_le_mul_of_nonneg_left (add_le_add hLo hHi) hB).trans ?_
    have h0 : 0 ≤ 6*q⁻¹*(Real.sqrt ell)⁻¹ := by positivity
    have h1 := le_mul_of_one_le_right h0 hL
    have he : 0/q*Real.log (q/ell)+0+2*1/(q*Real.sqrt ell)+(3*0/q+(Real.log (h/q)+2)*0+4*1/(q*Real.sqrt ell)) =
        6*q⁻¹*(Real.sqrt ell)⁻¹ := by simp only [div_eq_mul_inv,mul_inv]; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h1 hB).trans_eq (by ring)

end LevyProbe
