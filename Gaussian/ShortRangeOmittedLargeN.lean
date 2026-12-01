module

public import Gaussian.ShortRangeOmittedScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Constant-factor cutoff radii and small rigidity errors at the LSY scales. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- Replacing the admissible bulk scale by a fixed positive fraction preserves the
required smoothing relation for large `N`, using half the original slack exponent. -/
theorem eventually_shortRange_smoothing_at_fraction {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G t₀ : ℝ},
      t₀ ≤ (n:ℝ)^(-σ)*G^2 → t₀ ≤ (n:ℝ)^(-(σ/2))*(c*G)^2 := by
  have hPow : Tendsto (fun n : ℕ => (n:ℝ)^(σ/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hσ)).comp tendsto_natCast_atTop_atTop
  have hLarge : ∀ᶠ n : ℕ in atTop, (c^2)⁻¹ ≤ (n:ℝ)^(σ/2) :=
    hPow.eventually (eventually_ge_atTop _)
  filter_upwards [hLarge,eventually_ge_atTop (1:ℕ)] with n hn hN G t₀ hSmooth
  have hNp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_one.trans_le hN)
  have hSmall : (n:ℝ)^(-(σ/2)) ≤ c^2 := by
    rw [Real.rpow_neg hNp.le,← inv_inv (c^2)]
    exact inv_anti₀ (inv_pos.2 (sq_pos_of_pos hc)) hn
  have hSplit : (n:ℝ)^(-σ) = (n:ℝ)^(-(σ/2))*(n:ℝ)^(-(σ/2)) := by
    rw [← Real.rpow_add hNp]
    congr 1
    ring
  calc
    t₀ ≤ (n:ℝ)^(-σ)*G^2 := hSmooth
    _ = (n:ℝ)^(-(σ/2))*((n:ℝ)^(-(σ/2))*G^2) := by rw [hSplit,mul_assoc]
    _ ≤ (n:ℝ)^(-(σ/2))*(c^2*G^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hSmall (sq_nonneg G)) (Real.rpow_nonneg hNp.le _)
    _ = _ := by rw [mul_pow]

/-- The square-root force scale at a fixed fractional radius changes by its exact
constant factor. -/
theorem shortRange_square_root_fraction_scale {N c G : ℝ} (hc : 0 ≤ c) :
    (Real.sqrt (N*(c*G)))⁻¹ = (Real.sqrt c)⁻¹*(Real.sqrt (N*G))⁻¹ := by
  rw [show N*(c*G) = c*(N*G) by ring,Real.sqrt_mul hc,← one_div (Real.sqrt c*Real.sqrt (N*G)),
    ← div_div,div_eq_mul_inv (1 / Real.sqrt c),one_div]

/-- A rigidity error with exponent smaller than the cutoff exponent is eventually
less than half any fixed positive multiple of the cutoff length. -/
theorem eventually_shortRange_rigidity_le_half_cutoff
    {A c ε ωℓ : ℝ} (hc : 0 < c) (hExp : ε < ωℓ) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^ε/(n:ℝ) ≤ (c*(n:ℝ)^ωℓ/(n:ℝ))/2 := by
  have hPow : Tendsto (fun n : ℕ => (n:ℝ)^(ωℓ-ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hExp)).comp tendsto_natCast_atTop_atTop
  have hBig : ∀ᶠ n : ℕ in atTop, 2*A/c ≤ (n:ℝ)^(ωℓ-ε) :=
    hPow.eventually (eventually_ge_atTop _)
  filter_upwards [hBig,eventually_ge_atTop (1:ℕ)] with n hn hN
  have hNp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_one.trans_le hN)
  have h := (div_le_iff₀ hc).1 hn
  have hh := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hNp.le ε)
  have he : ((n:ℝ)^(ωℓ-ε)*c)*(n:ℝ)^ε = c*(n:ℝ)^ωℓ := by
    rw [mul_comm _ c,mul_assoc,← Real.rpow_add hNp,sub_add_cancel]
  rw [he] at hh
  rw [div_div]
  apply (div_le_div_iff₀ hNp (mul_pos hNp (by norm_num))).2
  nlinarith only [mul_le_mul_of_nonneg_right hh hNp.le]

end LevyProbe
