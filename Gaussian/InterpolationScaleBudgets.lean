module

public import Gaussian.WeakDiagonalScale

/-! The original microscopic matching and time separation imply the needed trace budgets. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Starting rank matching of order N^(β−1), with β smaller than both
height and error exponents, gives every scalar cutoff used by the local law. -/
theorem eventually_interpolation_matching_budgets
    {β δ ε C U c : ℝ} (hβ : 0 ≤ β) (hδ : β < δ) (hε : β < ε)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ b L : ℝ,
      b ≤ C*(n : ℝ)^(β-1) → L ≤ C/(n : ℝ) →
      b+L ≤ (n : ℝ)^(δ-1)/2 ∧
      4*(b+L)*U/(n : ℝ)^(δ-1) ≤ c/8 ∧
      4*(b+L)*U ≤ (n : ℝ)^ε/(n : ℝ) := by
  have hD₀ := (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hE₀ := (tendsto_rpow_neg_atTop (sub_pos.mpr hε)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hD : Tendsto (fun n : ℕ => (n : ℝ)^(β-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using hD₀
  have hE : Tendsto (fun n : ℕ => (n : ℝ)^(β-ε)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using hE₀
  have h1 : Tendsto (fun n : ℕ => 2*C*(n : ℝ)^(β-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul (2*C)
  have h2 : Tendsto (fun n : ℕ => 8*C*U*(n : ℝ)^(β-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul (8*C*U)
  have h3 : Tendsto (fun n : ℕ => 8*C*U*(n : ℝ)^(β-ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hE.const_mul (8*C*U)
  filter_upwards [eventually_ge_atTop (1 : ℕ),h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    h2.eventually_lt_const (by positivity : 0 < c/8),h3.eventually_lt_const zero_lt_one]
    with n hn h1 h2 h3
  intro b L hb hL
  let N : ℝ := n
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hSum : b+L ≤ 2*C*N^(β-1) := by
    have hInv : N⁻¹ ≤ N^(β-1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hβ])
    have hL' : L ≤ C*N^(β-1) := hL.trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInv hC)
    exact (add_le_add hb hL').trans_eq (by ring)
  have hPower (γ : ℝ) : N^(β-γ)*N^(γ-1) = N^(β-1) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hRatio (γ : ℝ) : N^(β-1)/N^(γ-1) = N^(β-γ) :=
    (div_eq_iff (Real.rpow_pos_of_pos hN _).ne').mpr (hPower γ).symm
  refine ⟨?_,?_,?_⟩
  · refine hSum.trans ?_
    rw [← hPower δ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hN.le (δ-1))).trans_eq (by
      change (1/2 : ℝ)*N^(δ-1) = N^(δ-1)/2
      ring)
  · have hNum := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSum (by norm_num : (0 : ℝ) ≤ 4)) hU
    refine (div_le_div_of_nonneg_right hNum (Real.rpow_nonneg hN.le (δ-1))).trans ?_
    have he : 4*(2*C*N^(β-1))*U/N^(δ-1) = 8*C*U*(N^(β-1)/N^(δ-1)) := by ring
    rw [he,hRatio]
    exact h2.le
  · have hNum := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSum (by norm_num : (0 : ℝ) ≤ 4)) hU
    refine hNum.trans ?_
    change 4*(2*C*N^(β-1))*U ≤ N^ε/N
    have hTarget : N^ε/N = N^(ε-1) := by rw [Real.rpow_sub hN,Real.rpow_one]
    rw [← hPower ε,hTarget]
    have he : 4*(2*C*(N^(β-ε)*N^(ε-1)))*U = (8*C*U*N^(β-ε))*N^(ε-1) := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right h3.le (Real.rpow_nonneg hN.le (ε-1))).trans_eq (one_mul _)

/-- The variance-time separation absorbs the squared-pole remainder and
keeps the convolution in the fixed high-height Gaussian corridor. -/
theorem eventually_interpolation_small_time_budgets
    {ε C H : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ s t₀ B : ℝ,
      0 ≤ s → 0 < t₀ → t₀ ≤ 1 → s ≤ (n : ℝ)^(-ε)*t₀ → B ≤ C/t₀ →
      s*B ≤ 1/4 ∧ s ≤ H^2/2 := by
  have hT := (tendsto_rpow_neg_atTop hε).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hC' := hT.const_mul C
  rw [mul_zero] at hC'
  filter_upwards [eventually_ge_atTop (1 : ℕ),hT.eventually_lt_const (by positivity : 0 < H^2/2),
    hC'.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4)] with n hn ht hC'
  intro s t₀ B hs ht₀ ht₁ hSmall hB
  have hN₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hN : 0 ≤ (n : ℝ)^(-ε) := Real.rpow_nonneg hN₀ _
  have hTop : s*(C/t₀) ≤ (n : ℝ)^(-ε)*C := by
    refine (mul_le_mul_of_nonneg_right hSmall (div_nonneg hC ht₀.le)).trans_eq ?_
    field_simp [ht₀.ne']
  refine ⟨(mul_le_mul_of_nonneg_left hB hs).trans (hTop.trans ?_),?_⟩
  · simpa only [Function.comp_def,mul_comm C] using hC'.le
  · exact (hSmall.trans (mul_le_of_le_one_right hN ht₁)).trans ht.le

end LevyProbe
