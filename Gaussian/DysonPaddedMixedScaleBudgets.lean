module

public import Gaussian.DysonPaddedDilation
public import Gaussian.LSYInterpolationInitialSeparation

/-! Original smoothing and rank matching imply the normalized padded budgets. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- The dimension and energy compression preserve the error bound used
for the microscopic padded rank matches. -/
theorem dysonPadded_scale_rank_error_le (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    dysonPaddedEnergyScale n*((n+1:ℕ):ℝ)^(β-1) ≤ ((2*n+1:ℕ):ℝ)^(β-1) := by
  let a := dysonPaddedEnergyScale n
  let M : ℝ := ((2*n+1:ℕ):ℝ)
  let N : ℝ := ((n+1:ℕ):ℝ)
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have ha₁ : a ≤ 1 := (dysonPaddedEnergyScale_bounds n).2
  have hM : 0 < M := by unfold M; positivity
  have hAM : a*M = N := (mul_comm a M).trans (mul_dysonPaddedEnergyScale n)
  have hA : a*a^(β-1) = a^β := by
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    congr 1
    ring
  change a*N^(β-1) ≤ M^(β-1)
  rw [← hAM,Real.mul_rpow ha.le hM.le,← mul_assoc,hA]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hM.le _) (Real.rpow_le_one ha.le ha₁ hβ)

/-- The new variance-clock separation costs at most a factor of two in
the power exponent because the padded dimension is at most the square of
the native dimension. -/
theorem dysonPadded_relativeClock_le (n : ℕ) {τ T t₀ : ℝ}
    (hτ : 0 ≤ τ) (ht₀ : 0 ≤ t₀) (hTime : T ≤ ((n+1:ℕ):ℝ)^(-τ)*t₀) :
    dysonPaddedEnergyScale n*T ≤ ((2*n+1:ℕ):ℝ)^(-(τ/2))*(dysonPaddedEnergyScale n*t₀) := by
  let a := dysonPaddedEnergyScale n
  let N : ℝ := ((n+1:ℕ):ℝ)
  let M : ℝ := ((2*n+1:ℕ):ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hN : 0 < N := by unfold N; positivity
  have hMN : M ≤ N^2 := by
    dsimp [M,N]
    push_cast
    nlinarith only [sq_nonneg (n:ℝ)]
  have hPower := Real.rpow_le_rpow_of_nonpos hM hMN (neg_nonpos.mpr (div_nonneg hτ (by norm_num : 0 ≤ (2 : ℝ))))
  have hEq : (N^2)^(-(τ/2)) = N^(-τ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  rw [hEq] at hPower
  have ha : 0 ≤ a := (dysonPaddedEnergyScale_pos n).le
  exact (mul_le_mul_of_nonneg_left hTime ha).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPower ht₀) ha).trans_eq (by ring))

/-- The original LSY smoothing bounds and rank errors directly imply the
square-root and linear margins in the normalized padded window. -/
theorem eventually_dysonPadded_mixed_margins {δ β d L : ℝ}
    (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2) (hd : 0 < d) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ : ℝ,
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → ((n+1:ℕ):ℝ)^δ*g ≤ t₀ →
      t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      let a := dysonPaddedEnergyScale n
      let M : ℝ := ((2*n+1:ℕ):ℝ)
      let N : ℝ := ((n+1:ℕ):ℝ)
      let r := d*(a*G)
      0 < a*t₀ ∧ a*t₀ ≤ 1 ∧ a*t₀ ≤ r ∧ 3*Real.sqrt (a*t₀) ≤ r ∧
        M^(β-1)+L/M ≤ r ∧ a*N^(β-1) ≤ r := by
  have hSep := (tendsto_add_atTop_nat 1).eventually
    (eventually_lsy_interpolation_initial_separation hδ hβ hβ₁ hL (half_pos hd))
  filter_upwards [hSep] with n hSep
  intro G g t₀ hG hG₁ hg ht₀ ht₁ a M N r
  obtain ⟨_,_,ht₀pos,ht₀₁,hT,hRoot,hRank⟩ := hSep G g t₀ hG hG₁ hg ht₀ ht₁
  have hb := dysonPaddedEnergyScale_bounds n
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hN : 0 < N := by unfold N; positivity
  have hMN : N ≤ M := by dsimp [N,M]; push_cast; linarith
  have hR : (d/2)*G ≤ r := by
    calc
      (d/2)*G = (1/2)*(d*G) := by ring
      _ ≤ a*(d*G) := mul_le_mul_of_nonneg_right hb.1 (by positivity)
      _ = r := by unfold r; ring
  have hTscale : a*t₀ ≤ t₀ := mul_le_of_le_one_left ht₀pos.le hb.2
  have hRankScale : M^(β-1)+L/M ≤ N^(β-1)+L/N := add_le_add
    (Real.rpow_le_rpow_of_nonpos hN hMN (by linarith only [hβ₁]))
    (div_le_div_of_nonneg_left hL hN hMN)
  exact ⟨mul_pos ha ht₀pos,hTscale.trans ht₀₁,hTscale.trans (hT.trans hR),
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTscale) (by norm_num : 0 ≤ (3:ℝ))).trans (hRoot.trans hR),
    hRankScale.trans (hRank.trans hR),
    (dysonPadded_scale_rank_error_le n hβ).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ L/M)).trans (hRankScale.trans (hRank.trans hR)))⟩

/-- The absolute native smoothing scales leave the inverse padded
dimension below the squared compressed bulk radius. -/
theorem eventually_inv_padded_dimension_le_bulk_sq {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ : ℝ,
      0 < G → ((n+1:ℕ):ℝ)^(δ-1) ≤ g →
      ((n+1:ℕ):ℝ)^δ*g ≤ t₀ → t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (((2*n+1:ℕ):ℝ))⁻¹ ≤ (dysonPaddedEnergyScale n*G)^2 := by
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hLarge := ((tendsto_rpow_atTop (show 0 < 3*δ by positivity)).comp hCast).eventually_ge_atTop (4 : ℝ)
  filter_upwards [hLarge] with n hLarge
  intro G g t₀ hG hg hLow hHigh
  let a := dysonPaddedEnergyScale n
  let N : ℝ := ((n+1:ℕ):ℝ)
  let M : ℝ := ((2*n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hMN : N ≤ M := by dsimp [N,M]; push_cast; linarith
  have hPow : N^(3*δ-1) ≤ G^2 := calc
    _ = N^δ*(N^δ*N^(δ-1)) := by
      rw [← Real.rpow_add hN,← Real.rpow_add hN]; congr 1; ring
    _ ≤ N^δ*t₀ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ N^δ)).trans hLow) (by positivity)
    _ ≤ N^δ*(N^(-δ)*G^2) := mul_le_mul_of_nonneg_left hHigh (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,one_mul]
  have hF : 4/N ≤ G^2 := by
    have h := div_le_div_of_nonneg_right (show 4 ≤ N^(3*δ) from hLarge) hN.le
    exact h.trans ((by rw [Real.rpow_sub hN,Real.rpow_one] : N^(3*δ)/N = N^(3*δ-1)).le.trans hPow)
  have ha : 1/2 ≤ a := (dysonPaddedEnergyScale_bounds n).1
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ (1/2 : ℝ)*G) (mul_le_mul_of_nonneg_right ha hG.le) 2
  calc
    M⁻¹ ≤ N⁻¹ := inv_anti₀ hN hMN
    _ ≤ G^2/4 := by rw [le_div_iff₀ (by norm_num : 0 < (4 : ℝ)),← div_eq_inv_mul]; simpa [div_eq_mul_inv,mul_comm] using hF
    _ ≤ (a*G)^2 := by nlinarith only [hSq]

end LevyProbe
