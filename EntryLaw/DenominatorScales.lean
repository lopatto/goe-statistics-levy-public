module

public import EntryLaw.DenominatorInduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! Uniform size and height bounds for the Gaussian and trace errors in the
denominator induction. -/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

private theorem tendsto_log_pow_mul_inverse_nat_power_zero (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log N)^k * (N : ℝ)^(-a)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with N
  change (Real.log N)^(k : ℝ) / (N : ℝ)^a = (Real.log N)^k * (N : ℝ)^(-a)
  rw [Real.rpow_natCast, Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]

/-- The induction depth plus the removed pivot is eventually at most twice the
squared logarithm of the size. -/
theorem eventually_denominatorDepth_add_one_le :
    ∀ᶠ N : ℕ in atTop, ((denominatorInductionDepth N : ℕ) : ℝ)+1 ≤ 2*(Real.log N)^2 := by
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop 2] with N hN
  let L := Real.log N
  let J := Real.log L
  have hL : 2 ≤ L := hN
  have hL₀ : 0 < L := zero_lt_two.trans_le hL
  have hJ : 0 ≤ J := Real.log_nonneg (one_le_two.trans hL)
  have hJL : J ≤ L := (Real.log_le_sub_one_of_pos hL₀).trans (by linarith)
  have hSq := pow_le_pow_left₀ hJ hJL (2 : ℕ)
  have hM : (denominatorInductionDepth N : ℝ) < J^2+1 := Nat.ceil_lt_add_one (sq_nonneg J)
  nlinarith [sq_nonneg (L-2)]

/-- The active dimensions of all minors in the iteration are at least half the
full dimension for large sizes. -/
theorem eventually_activeMinor_size_ge_half :
    ∀ᶠ N : ℕ in atTop, ∀ u ≤ denominatorInductionDepth N, (N : ℝ)/2 ≤ ((N-(u+1) : ℕ) : ℝ) := by
  have hT := (tendsto_log_pow_mul_inverse_nat_power_zero 2 (zero_lt_one : (0 : ℝ) < 1)).const_mul 2
  have hT' : Tendsto (fun N : ℕ => 2*(Real.log N)^2 / (N : ℝ)) atTop (𝓝 0) := by
    rw [mul_zero] at hT
    refine hT.congr' ?_
    filter_upwards with N
    simp only [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_one, div_eq_mul_inv, mul_assoc]
  filter_upwards [eventually_denominatorDepth_add_one_le, hT'.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_ge_atTop (1 : ℕ)] with N hM hSmall hN
  intro u hu
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hu' : (u : ℝ)+1 ≤ (N : ℝ)/2 := by
    have h := (div_lt_iff₀ hn).mp hSmall
    have hU : (u : ℝ) ≤ denominatorInductionDepth N := Nat.cast_le.mpr hu
    nlinarith
  rw [Nat.cast_sub (by exact_mod_cast (show (u : ℝ)+1 ≤ (N : ℝ) from hu'.trans (by linarith)))]
  push_cast
  linarith

private theorem inverse_sizePower_height_le {ϖ η a : ℝ}
    {N : ℕ} (hN : 0 < N) (hHeight : (N : ℝ)^(-ϖ) ≤ η) :
    1 / ((N : ℝ)^a * η) ≤ (N : ℝ)^(ϖ-a) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA : 0 < (N : ℝ)^a := Real.rpow_pos_of_pos hn _
  have hV : 0 < (N : ℝ)^(-ϖ) := Real.rpow_pos_of_pos hn _
  calc
    _ ≤ 1 / ((N : ℝ)^a * (N : ℝ)^(-ϖ)) :=
      one_div_le_one_div_of_le (mul_pos hA hV) (mul_le_mul_of_nonneg_left hHeight hA.le)
    _ = _ := by
      rw [← Real.rpow_add hn, one_div, ← Real.rpow_neg hn.le]
      congr 1
      ring

/-- eventg: the trace-transfer error vanishes uniformly in the active minor
size and the allowed height. -/
theorem eventually_denominatorTrace_transfer_error_le {ϖ e : ℝ} (hϖ : ϖ < 1/2)
    (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ u ≤ denominatorInductionDepth N, ∀ η : ℝ, 0 < η →
      (N : ℝ)^(-ϖ) ≤ η →
      2*((u : ℝ)+1)/((N : ℝ)*η) + 4*Real.log N/(Real.sqrt N*η) ≤ e := by
  have h1 : 0 < 1-ϖ := by linarith
  have h2 : 0 < 1/2-ϖ := sub_pos.mpr hϖ
  have hA := (tendsto_log_pow_mul_inverse_nat_power_zero 2 h1).const_mul 4
  have hB := (tendsto_log_pow_mul_inverse_nat_power_zero 1 h2).const_mul 4
  have hT : Tendsto (fun N : ℕ => 4*(Real.log N)^2*(N : ℝ)^(ϖ-1) +
      4*Real.log N*(N : ℝ)^(ϖ-1/2)) atTop (𝓝 0) := by
    have h := hA.add hB
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards with N
    simp only [pow_one, ← mul_assoc, neg_sub]
  filter_upwards [hT.eventually_lt_const he, eventually_denominatorDepth_add_one_le,
    eventually_ge_atTop (1 : ℕ)] with N hErr hSize hN
  intro u hu η hη hHeight
  have hn : 0 < N := Nat.succ_le_iff.mp hN
  have hb : (u : ℝ)+1 ≤ 2*(Real.log N)^2 :=
    (add_le_add (Nat.cast_le.mpr hu) (le_refl 1)).trans hSize
  have hR₁ := inverse_sizePower_height_le (a := 1) hn hHeight
  have hR₂ := inverse_sizePower_height_le (a := 1/2) hn hHeight
  rw [Real.rpow_one] at hR₁
  rw [← Real.sqrt_eq_rpow] at hR₂
  have hL : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  calc
    _ = (2*((u : ℝ)+1)) * (1/((N : ℝ)*η)) +
        (4*Real.log N) * (1/(Real.sqrt N*η)) := by ring
    _ ≤ 4*(Real.log N)^2*(N : ℝ)^(ϖ-1) + 4*Real.log N*(N : ℝ)^(ϖ-1/2) := by
      apply add_le_add
      · exact mul_le_mul (by linarith) hR₁ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left hR₂ (by positivity)
    _ ≤ _ := hErr.le

/-- The Gaussian covariance condition and diagonal deviation use this uniform
vanishing scale. -/
theorem eventually_denominatorGaussian_scale_le (k : ℕ) {ϖ e : ℝ}
    (hϖ : ϖ < 1/2) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      (Real.log N)^k/(Real.sqrt N*η) ≤ e := by
  have hT := tendsto_log_pow_mul_inverse_nat_power_zero k (sub_pos.mpr hϖ)
  filter_upwards [hT.eventually_lt_const he, eventually_ge_atTop (1 : ℕ)] with N hErr hN
  intro η hη hHeight
  have hn := Nat.succ_le_iff.mp hN
  have hR := inverse_sizePower_height_le (a := 1/2) hn hHeight
  rw [← Real.sqrt_eq_rpow] at hR
  have hL : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  rw [div_eq_mul_inv, ← one_div]
  refine (mul_le_mul_of_nonneg_left hR (pow_nonneg hL _)).trans ?_
  simpa only [neg_sub] using hErr.le

end LevyProbe
