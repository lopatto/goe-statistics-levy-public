module

public import Gaussian.LSYNativePaddedShiftClock

/-! The native preimage of the padded shift test fits the deformed contour. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped NNReal

namespace LevyProbe

/-- The native profile is the exact inverse compression of the padded
one. Its time and radius have bounded-factor power scales, and the
physical cutoff is inside the independent deformed flow's time scale. -/
theorem eventually_lsy_nativePreimage_profile_scales
    {ω₁ ωℓ κ ω₃ ξ : ℝ} (hω₁ : 0 < ω₁) (hκ : 0 ≤ κ) (hJump : ω₁ < ωℓ)
    (hGap : ω₁+κ < ω₃) (hω₃ : ω₃ < 1) (hξ : ξ ≤ ω₁)
    {density : ℝ≥0} (hρ : 0 < density) (H : ℝ) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let compression := N/M
      let time := Real.toNNReal (M^(ω₁-1)/compression)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(density:ℝ)))
      let r := M^(ω₁+κ-1)/compression
      let t₃ := N^(ω₃-1)
      let ε := N^(ξ-1)
      0 < time ∧ time ≤ 1 ∧ time ≤ cutoff ∧ (time:ℝ) ≤ r ∧
      N^(ω₁-1) ≤ (time:ℝ) ∧ (time:ℝ) ≤ (2:ℝ)^ω₁*N^(ω₁-1) ∧
      N^(ω₁+κ-1) ≤ r ∧ r ≤ (2:ℝ)^(ω₁+κ)*N^(ω₁+κ-1) ∧
      0 < ε ∧ ε ≤ (time:ℝ) ∧ ε ≤ H ∧ 2*r/(density:ℝ) ≤ t₃ := by
  have hρ' : 0 < (density:ℝ) := hρ
  have hω : ω₁+κ < 1 := hGap.trans hω₃
  have hξ₁ : ξ < 1 := hξ.trans_lt ((le_add_of_nonneg_right hκ).trans_lt hω)
  have hεLim : Tendsto (fun n : ℕ => (n:ℝ)^(ξ-1)) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hξ₁)).comp tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ => (n:ℝ)^(-(1-ξ))) atTop (nhds 0) at h
    simpa only [neg_sub] using h
  filter_upwards [eventually_gt_atTop (0:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (density:ℝ) (sub_pos.mpr hJump),
    eventually_shortRangeConstant_le_nat_rpow ((2:ℝ)^ω₁) (show 0 < 1-ω₁ by linarith only [hκ,hω]),
    eventually_shortRangeConstant_le_nat_rpow (2*(2:ℝ)^(ω₁+κ)/(density:ℝ)) (sub_pos.mpr hGap),
    hεLim.eventually (Iio_mem_nhds hH)] with n hn hJumpN hTimeN hRadN hεH
  intro N M compression time cutoff r t₃ ε
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNM : N ≤ M := by unfold N M; exact_mod_cast (show n ≤ 2*n-1 by omega)
  have hM₂ : M ≤ 2*N := by unfold N M; exact_mod_cast (show 2*n-1 ≤ 2*n by omega)
  have hM : 0 < M := hN.trans_le hNM
  have hM₁ : 1 ≤ M := hN₁.trans hNM
  have hcompression : 0 < compression := div_pos hN hM
  have ht : (time:ℝ) = M^(ω₁-1)/compression := Real.coe_toNNReal _ (by positivity)
  have hc : (cutoff:ℝ) = M^ωℓ/(N*(density:ℝ)) := Real.coe_toNNReal _ (by positivity)
  obtain ⟨htLo,htHi⟩ := lsy_native_preimage_padded_power_bounds hN hNM hM₂ hω₁.le
  obtain ⟨hrLo,hrHi⟩ := lsy_native_preimage_padded_power_bounds hN hNM hM₂ (add_nonneg hω₁.le hκ)
  have htLo' : N^(ω₁-1) ≤ (time:ℝ) := by rw [ht]; exact htLo
  have htHi' : (time:ℝ) ≤ (2:ℝ)^ω₁*N^(ω₁-1) := by rw [ht]; exact htHi
  have hTime₁ : time ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    calc
      _ ≤ (2:ℝ)^ω₁*N^(ω₁-1) := htHi'
      _ ≤ N^(1-ω₁)*N^(ω₁-1) := mul_le_mul_of_nonneg_right hTimeN (Real.rpow_nonneg hN.le _)
      _ = _ := by rw [← Real.rpow_add hN,show 1-ω₁+(ω₁-1)=0 by ring,Real.rpow_zero]
  have hR : (time:ℝ) ≤ r := by
    rw [ht]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hκ])) hcompression.le
  have hJump' : (density:ℝ) ≤ M^(ωℓ-ω₁) :=
    hJumpN.trans (Real.rpow_le_rpow hN.le hNM (sub_nonneg.mpr hJump.le))
  have hTimeCut : time ≤ cutoff := by
    apply NNReal.coe_le_coe.mp
    rw [ht,hc]
    have hEq : M^(ω₁-1)/compression = M^ω₁/N := by
      unfold compression
      rw [Real.rpow_sub hM,Real.rpow_one]
      field_simp
    rw [hEq]
    apply (le_div_iff₀ (mul_pos hN hρ')).mpr
    calc
      _ = (density:ℝ)*M^ω₁ := by field_simp
      _ ≤ M^(ωℓ-ω₁)*M^ω₁ := mul_le_mul_of_nonneg_right hJump' (Real.rpow_nonneg hM.le _)
      _ = _ := by rw [← Real.rpow_add hM,sub_add_cancel]
  have hSep : 2*r/(density:ℝ) ≤ t₃ := calc
    _ ≤ 2*((2:ℝ)^(ω₁+κ)*N^(ω₁+κ-1))/(density:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrHi zero_le_two) hρ'.le
    _ = (2*(2:ℝ)^(ω₁+κ)/(density:ℝ))*N^(ω₁+κ-1) := by ring
    _ ≤ N^(ω₃-(ω₁+κ))*N^(ω₁+κ-1) := mul_le_mul_of_nonneg_right hRadN (Real.rpow_nonneg hN.le _)
    _ = _ := by unfold t₃; rw [← Real.rpow_add hN]; congr 1; ring
  exact ⟨NNReal.coe_pos.mp ((Real.rpow_pos_of_pos hN _).trans_le htLo'),hTime₁,hTimeCut,
    hR,htLo',htHi',hrLo,hrHi,Real.rpow_pos_of_pos hN _,
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hξ])).trans htLo',hεH.le,hSep⟩

/-- The shrinking bulk radius is wide enough for the deformed contour.
The original square-width upper bound makes its square-root separation
uniform, even without a fixed lower bound on the radius. -/
theorem eventually_lsy_deformedContour_relative_width {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R t a : ℝ), 0 < R → 0 < t → t ≤ 1 → a ≤ t →
      t ≤ (n:ℝ)^(-δ)*R^2 →
      let q := R/2
      2*t ≤ q ∧ a+8*Real.sqrt t ≤ q := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 32 (half_pos hδ)] with n hn hGain
  intro R t a hR ht ht₁ ha hWidth q
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hSmall : N^(-δ/2) ≤ 1/32 := by
    rw [show -δ/2 = -(δ/2) by ring,Real.rpow_neg hN.le]
    simpa only [one_div] using (inv_anti₀ (by norm_num : (0:ℝ) < 32) hGain)
  have hSqrt : Real.sqrt t ≤ R/32 := calc
    _ ≤ Real.sqrt (N^(-δ)*R^2) := Real.sqrt_le_sqrt hWidth
    _ = N^(-δ/2)*R := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hN.le _),Real.sqrt_sq hR.le,
        Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
      congr 2
      ring
    _ ≤ (1/32)*R := mul_le_mul_of_nonneg_right hSmall hR.le
    _ = _ := by ring
  have htS : t ≤ Real.sqrt t := calc
    _ = (Real.sqrt t)^2 := (Real.sq_sqrt ht.le).symm
    _ = Real.sqrt t*Real.sqrt t := pow_two _
    _ ≤ 1*Real.sqrt t := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr ht₁) (Real.sqrt_nonneg _)
    _ = _ := one_mul _
  exact ⟨by unfold q; linarith only [htS,hSqrt,hR],by unfold q; linarith only [ha,htS,hSqrt,hR]⟩

end LevyProbe
