module

public import Gaussian.DeformedShiftHighTraceSchurThreshold

/-! The high-height Schur threshold retains its Gaussian time factor. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The same high-height Gaussian Schur event gives a square-root-time
threshold once the spectral height exceeds the square root of time. -/
theorem deformedDiagonalSchurThreshold_le_sqrt_time_of_large_height
    {n : ℕ} (w : UpperEntries n) (i : Fin n) {t E a L : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (hta : Real.sqrt t ≤ a) (hL : 1 ≤ L) :
    deformedDiagonalSchurThreshold w t i E a L ≤ 200006*L^2*Real.sqrt t/Real.sqrt n := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hSN := Real.sqrt_pos.2 hN
  have hS := Real.sqrt_nonneg t
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hL₂ : L ≤ L^2 := by nlinarith only [mul_nonneg hL₀ (sub_nonneg.mpr hL)]
  have hL₂₁ : 1 ≤ L^2 := hL.trans hL₂
  have hMinor : (normalizedMinorResolventTrace w i E a).im ≤ a⁻¹ :=
    (Complex.im_le_norm _).trans (norm_normalizedMinorResolventTrace_le_inv_abs_height w i E ha.ne' |>.trans_eq
      (by rw [abs_of_pos ha]))
  have hRoot : Real.sqrt ((normalizedMinorResolventTrace w i E a).im/((n : ℝ)*a)) ≤
      (Real.sqrt (n : ℝ))⁻¹*a⁻¹ := by
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hMinor (mul_pos hN ha).le)).trans_eq ?_
    rw [show a⁻¹/((n : ℝ)*a) = (n : ℝ)⁻¹*(a⁻¹)^2 by field_simp [hN.ne',ha.ne'],
      Real.sqrt_mul (inv_nonneg.mpr hN.le),Real.sqrt_inv,Real.sqrt_sq (inv_nonneg.mpr ha.le)]
  have hSNle : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    (Real.sqrt_le_left hN.le).2 (by nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN₁)])
  have ht' : t/a ≤ Real.sqrt t := by
    apply (div_le_iff₀ ha).2
    calc
      t = Real.sqrt t*Real.sqrt t := (Real.sq_sqrt ht).symm.trans (by ring)
      _ ≤ Real.sqrt t*a := mul_le_mul_of_nonneg_left hta hS
  have hDiag : (2*L)*(Real.sqrt t*(Real.sqrt (n : ℝ))⁻¹*Real.sqrt 2) ≤
      4*L^2*Real.sqrt t/Real.sqrt n := by
    have hTwo : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    calc
      _ ≤ (2*L^2)*(Real.sqrt t*(Real.sqrt (n : ℝ))⁻¹*2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL₂ (by norm_num))
          (mul_le_mul_of_nonneg_left hTwo (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hRow : 200000*L^2*t*Real.sqrt ((normalizedMinorResolventTrace w i E a).im/((n : ℝ)*a)) ≤
      200000*L^2*Real.sqrt t/Real.sqrt n := by
    calc
      _ ≤ 200000*L^2*t*((Real.sqrt (n : ℝ))⁻¹*a⁻¹) :=
        mul_le_mul_of_nonneg_left hRoot (by positivity)
      _ = (200000*L^2/Real.sqrt n)*(t/a) := by ring
      _ ≤ (200000*L^2/Real.sqrt n)*Real.sqrt t := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = _ := by ring
  have hRank : 2*t/((n : ℝ)*a) ≤ 2*L^2*Real.sqrt t/Real.sqrt n := by
    calc
      _ = (2/(n : ℝ))*(t/a) := by ring
      _ ≤ (2/(n : ℝ))*Real.sqrt t := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ ≤ (2/Real.sqrt n)*Real.sqrt t := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hSN hSNle) hS
      _ ≤ (2*L^2/Real.sqrt n)*Real.sqrt t := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [hL₂₁]) hSN.le) hS
      _ = _ := by ring
  unfold deformedDiagonalSchurThreshold
  exact (add_le_add (add_le_add hDiag hRow) hRank).trans_eq (by ring)

end LevyProbe
