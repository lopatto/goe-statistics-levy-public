module

public import Gaussian.LSYNativePaddedShiftClock
public import Gaussian.LSYPaddedShiftSampling

/-! The native cutoff shift uses the exact inverse of the padded heat profile's three scales. -/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal

namespace LevyProbe

/-- The nominal padded time, jump cutoff and spatial cutoff pull back
exactly under compression. Their native powers satisfy all scalar
hypotheses of the original cutoff shift estimate. -/
theorem eventually_lsy_padded_native_primitive_clock {ρ : ℝ≥0} (hρ : 0 < ρ)
    {ω₁ ωℓ ε : ℝ} (hω₁ : 0 ≤ ω₁) (hJump : ω₁ < ωℓ) (hε : 0 ≤ ε) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let κNN : ℝ≥0 := ⟨κ,(dysonPaddedEnergyScale_pos n).le⟩
      let t₁ := M^(ω₁-1)
      let jump := M^ωℓ*(M*(ρ:ℝ))⁻¹
      let time := (t₁/κ).toNNReal
      let cutoff := (jump/κ).toNNReal
      let R := t₁*M^ε/κ
      N^(ω₁-1) ≤ (time:ℝ) ∧ time ≤ cutoff ∧
      0 < R ∧ R ≤ 2^(ω₁+ε)*N^(ω₁+ε-1) ∧
      κNN*time = t₁.toNNReal ∧ κNN*cutoff = jump.toNNReal ∧ κ*R = t₁*M^ε := by
  have hPower := (tendsto_add_atTop_nat 1).eventually
    (eventually_shortRangeConstant_le_nat_rpow (ρ:ℝ) (sub_pos.mpr hJump))
  filter_upwards [hPower] with n hPower
  intro N M κ κNN t₁ jump time cutoff R
  have hN : 0 < N := by unfold N; positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hM₂ : M ≤ 2*N := by unfold N M; push_cast; linarith only
  have hM : 0 < M := hN.trans_le hNM
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκ' : κ = N/M := rfl
  have hρ' : 0 < (ρ:ℝ) := hρ
  have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos hM _
  have hJump₀ : 0 < jump := by unfold jump; positivity
  have ht : (time:ℝ) = t₁/κ := Real.coe_toNNReal _ (div_nonneg ht₁.le hκ.le)
  have hc : (cutoff:ℝ) = jump/κ := Real.coe_toNNReal _ (div_nonneg hJump₀.le hκ.le)
  have hρM : (ρ:ℝ) ≤ M^(ωℓ-ω₁) := hPower.trans
    (Real.rpow_le_rpow hN.le hNM (sub_nonneg.mpr hJump.le))
  have hTJump : t₁ ≤ jump := by
    unfold t₁ jump
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (mul_pos hM hρ')).2
    calc
      _ = (ρ:ℝ)*M^ω₁ := by rw [Real.rpow_sub hM,Real.rpow_one]; field_simp
      _ ≤ M^(ωℓ-ω₁)*M^ω₁ := mul_le_mul_of_nonneg_right hρM (by positivity)
      _ = _ := by rw [← Real.rpow_add hM,sub_add_cancel]
  have hR : R = M^(ω₁+ε-1)/κ := by
    dsimp only [R,t₁]
    rw [← Real.rpow_add hM,show ω₁-1+ε=ω₁+ε-1 by ring]
  refine ⟨?_,?_,by unfold R; positivity,?_,?_,?_,?_⟩
  · rw [ht,hκ']
    exact (lsy_native_preimage_padded_power_bounds hN hNM hM₂ hω₁).1
  · change (time:ℝ) ≤ (cutoff:ℝ)
    rw [ht,hc]
    exact div_le_div_of_nonneg_right hTJump hκ.le
  · rw [hR,hκ']
    exact (lsy_native_preimage_padded_power_bounds hN hNM hM₂ (add_nonneg hω₁ hε)).2
  · apply NNReal.eq
    change κ*(time:ℝ) = (t₁.toNNReal:ℝ)
    rw [ht,Real.coe_toNNReal _ ht₁.le,mul_div_cancel₀ _ hκ.ne']
  · apply NNReal.eq
    change κ*(cutoff:ℝ) = (jump.toNNReal:ℝ)
    rw [hc,Real.coe_toNNReal _ hJump₀.le,mul_div_cancel₀ _ hκ.ne']
  · unfold R
    exact mul_div_cancel₀ _ hκ.ne'

end LevyProbe
