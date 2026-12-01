module

public import Gaussian.LSYAuxiliaryGOEScales
public import Gaussian.InterpolationCenterScale

/-! The auxiliary continuous center error is smaller than a microscopic gap. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- A lower multiple of the reference smoothing scale and an upper
multiple of the observation clock preserve the same center-error power. -/
theorem lsy_auxiliaryGOE_center_error_power_le {M t₀ T C ω₀ ω₁ e : ℝ}
    (hM : 0 < M) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (h₀ : (1/2)*M^(ω₀-1) ≤ t₀) (h₁ : T ≤ 9*M^(ω₁-1)) :
    C*T*M^e/Real.sqrt (M*t₀) ≤ 18*C*M^(e+ω₁-1-ω₀/2) := by
  let base := M*M^(ω₀-1)
  have hBase : 0 < base := mul_pos hM (Real.rpow_pos_of_pos hM _)
  have ht₀ := (mul_pos (by norm_num : 0 < (1/2:ℝ)) (Real.rpow_pos_of_pos hM (ω₀-1))).trans_le h₀
  have hT₀ : 0 < M*t₀ := mul_pos hM ht₀
  have hS : (1/2)*Real.sqrt base ≤ Real.sqrt (M*t₀) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hBase.le,Real.sq_sqrt hT₀.le]
    have h := mul_le_mul_of_nonneg_left h₀ hM.le
    unfold base
    linarith only [h,mul_nonneg hM.le (Real.rpow_nonneg hM.le (ω₀-1))]
  have hS₀ : 0 < (1/2)*Real.sqrt base := mul_pos (by norm_num) (Real.sqrt_pos.mpr hBase)
  have hU : C*T*M^e ≤ C*(9*M^(ω₁-1))*M^e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC) (Real.rpow_nonneg hM.le _)
  calc
    _ ≤ (C*(9*M^(ω₁-1))*M^e)/((1/2)*Real.sqrt base) :=
      div_le_div₀ (by positivity) hU hS₀ hS
    _ = (18*C)*(M^(ω₁-1)*M^e/Real.sqrt base) := by ring
    _ = _ := by unfold base; rw [interpolationCenter_time_scale hM]

/-- The balancing pole is in the true padded trace rectangle and is above
the native inverse mesh after the exact energy conversion. -/
theorem eventually_lsy_auxiliaryGOE_center_height {ω₀ σ : ℝ} (hσ : 0 < σ)
    (hωσ : σ < ω₀/2) (kHeight : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t₀ : ℝ,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let η := Real.sqrt (t₀/M)
      (1/2)*M^(ω₀-1) ≤ t₀ → t₀ ≤ 1 →
      η ∈ Icc (M^(σ-1)) (M^kHeight) ∧ N⁻¹ ≤ η/κ := by
  have hCast : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  filter_upwards [hCast.eventually (eventually_shortRangeConstant_le_nat_rpow 2
    (show 0 < ω₀-2*σ by linarith only [hωσ]))] with n hGrowth
  intro t₀ N M κ η h₀ h₁
  have hN : 0 < N := by unfold N; positivity
  have hM : 0 < M := by unfold M; positivity
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast (by omega : 1 ≤ 2*n+1)
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have ht : 0 < t₀ := (mul_pos (by norm_num : 0 < (1/2:ℝ)) (Real.rpow_pos_of_pos hM _)).trans_le h₀
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hηL : M^(σ-1) ≤ η := by
    apply (sq_le_sq₀ (Real.rpow_nonneg hM.le _) hη).mp
    unfold η
    rw [Real.sq_sqrt (by positivity),pow_two,← Real.rpow_add hM]
    apply (le_div_iff₀ hM).mpr
    have he : M^(σ-1+(σ-1))*M = M^(2*σ-1) := calc
      _ = M^(σ-1+(σ-1))*M^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hM]; congr 1; ring
    rw [he]
    change 2 ≤ M^(ω₀-2*σ) at hGrowth
    have h := mul_le_mul_of_nonneg_right hGrowth (Real.rpow_nonneg hM.le (2*σ-1))
    rw [← Real.rpow_add hM,show ω₀-2*σ+(2*σ-1)=ω₀-1 by ring] at h
    linarith only [h,h₀]
  have hηU : η ≤ M^kHeight := by
    have hh : η ≤ 1 := by
      unfold η
      rw [Real.sqrt_le_iff,one_pow]
      exact ⟨zero_le_one,(div_le_one hM).mpr (h₁.trans hM₁)⟩
    exact hh.trans (one_le_pow₀ hM₁)
  have hInverse : κ*N⁻¹ = M⁻¹ := by
    change (N/M)*N⁻¹ = M⁻¹
    field_simp [hN.ne',hM.ne']
  refine ⟨⟨hηL,hηU⟩,(le_div_iff₀ hκ).mpr ?_⟩
  rw [mul_comm N⁻¹ κ,hInverse,← Real.rpow_neg_one]
  exact (Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith only [hσ])).trans hηL

end LevyProbe
