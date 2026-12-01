module

public import Gaussian.ShortRangeDuhamelPowerScales

/-! The auxiliary Gaussian split of the original deformed start uses admissible times. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The independent smoothing increment in LSY (7.18) leaves an earlier
time comparable to the original startup time. The earlier law still
satisfies the native local-law inequalities with a smaller exponent. -/
theorem eventually_lsy_deformedConditionalClock
    {d δ τ ω₀ ω₃ : ℝ} (hδ : 0 < δ) (hδd : δ < d) (hτ : 0 < τ)
    (hGap : ω₃ < ω₀) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₃ := N^(ω₃-1)
      ∀ G g s : ℝ, 0 < G → G ≤ 1 → N^(d-1) ≤ g →
        N^d*g ≤ s → s ≤ N^(-d)*G^2 → τ*N^(ω₀-1) ≤ s →
        let early := s-t₃
        0 < t₃ ∧ t₃ ≤ s/2 ∧ s/2 ≤ early ∧ 0 < early ∧
        N^(δ-1) ≤ g ∧ N^(2*δ)*g < G ∧
        N^δ*g ≤ early ∧ early ≤ N^(-δ)*G := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (2/τ) (sub_pos.mpr hGap),
    eventually_shortRangeConstant_le_nat_rpow 2 (sub_pos.mpr hδd)] with n hn hΔ hSize
  intro N t₃ G g s hG hG₁ hg hsLo hsHi hsScale early
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN₁ : 1 < N := one_lt_two.trans_le hN₂
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hT₃ : 0 < t₃ := Real.rpow_pos_of_pos hN _
  have hSmall : t₃ ≤ s/2 := by
    have h := mul_le_mul_of_nonneg_right hΔ hT₃.le
    change (2/τ)*N^(ω₃-1) ≤ N^(ω₀-ω₃)*N^(ω₃-1) at h
    rw [← Real.rpow_add hN,show ω₀-ω₃+(ω₃-1)=ω₀-1 by ring] at h
    have h' := mul_le_mul_of_nonneg_left h hτ.le
    have hCancel : τ*((2/τ)*N^(ω₃-1)) = 2*t₃ := by unfold t₃; field_simp
    rw [hCancel] at h'
    exact (le_div_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
      (by rw [mul_comm t₃]; exact h'.trans hsScale)
  have hs : 0 < s := (mul_pos hτ (Real.rpow_pos_of_pos hN _)).trans_le hsScale
  have hEarly : s/2 ≤ early := by unfold early; linarith only [hSmall]
  have hGsq : G^2 ≤ G := by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hG₁)]
  have hg' : N^(δ-1) ≤ g :=
    (Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hδd])).trans hg
  have hInterior : N^(2*δ)*g < G := by
    calc
      _ < N^(2*d)*g := mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow_of_exponent_lt hN₁ (by linarith only [hδd])) hg₀
      _ = N^d*(N^d*g) := by rw [show 2*d=d+d by ring,Real.rpow_add hN]; ring
      _ ≤ N^d*(N^(-d)*G^2) :=
        mul_le_mul_of_nonneg_left (hsLo.trans hsHi) (Real.rpow_nonneg hN.le _)
      _ = G^2 := by
        rw [← mul_assoc,← Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,one_mul]
      _ ≤ _ := hGsq
  have hEarlyLo : N^δ*g ≤ early := by
    have h := mul_le_mul_of_nonneg_right hSize (mul_nonneg (Real.rpow_nonneg hN.le δ) hg₀.le)
    change 2*(N^δ*g) ≤ N^(d-δ)*(N^δ*g) at h
    have hEq : N^(d-δ)*(N^δ*g) = N^d*g := by
      rw [← mul_assoc,← Real.rpow_add hN,sub_add_cancel]
    rw [hEq] at h
    have h' : N^δ*g ≤ s/2 := (le_div_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
      (by rw [mul_comm (N^δ*g)]; exact h.trans hsLo)
    exact h'.trans hEarly
  have hEarlyHi : early ≤ N^(-δ)*G := calc
    _ ≤ s := sub_le_self _ hT₃.le
    _ ≤ N^(-d)*G^2 := hsHi
    _ ≤ N^(-δ)*G^2 := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN₁.le (neg_le_neg hδd.le)) (sq_nonneg G)
    _ ≤ _ := mul_le_mul_of_nonneg_left hGsq (Real.rpow_nonneg hN.le _)
  exact ⟨hT₃,hSmall,hEarly,(half_pos hs).trans_le hEarly,hg',hInterior,hEarlyLo,hEarlyHi⟩

end LevyProbe
