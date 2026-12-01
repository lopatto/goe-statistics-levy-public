module

public import Gaussian.TruncatedCauchyLabelDensity
public import Gaussian.ShortRangeEndpointObservationEnvelope
public import Gaussian.ShortRangeNativeVarianceClock

/-! The deterministic homogeneous target has uniformly bounded sampled row mass. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators NNReal

namespace LevyProbe

/-- The true sampled label profile has a density-only absolute row bound
through the variance window. The width in rank units is (N t). -/
theorem exists_sum_abs_truncatedCauchyLabelDensity_row_le {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ R : ℝ, 0 < R ∧ ∀ {n : ℕ} (time cutoff : ℝ≥0) (i : Fin n) (s : Finset (Fin n)),
      1 ≤ (n:ℝ)*(time:ℝ) → time ≤ cutoff →
      (∑ j ∈ s, |(n:ℝ)⁻¹*truncatedCauchyLabelDensity time ρ cutoff (((i:ℝ)-(j:ℝ))/(n:ℝ))|) ≤ R := by
  let a := Real.pi*(ρ:ℝ)^2
  let C := 3*Real.exp (2*(ρ:ℝ)*(Real.pi+1))*((a/Real.pi)*(1+(a^2)⁻¹))
  have hC : 0 < C := by unfold C a; positivity
  refine ⟨2*(C*Real.pi),by positivity,?_⟩
  intro n time cutoff i s hWidth hCut
  let N := (n:ℝ)
  let width := N*(time:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hW : 0 < width := zero_lt_one.trans_le hWidth
  have ht : 0 < (time:ℝ) := (mul_pos_iff_of_pos_left hN).mp hW
  have ht' : 0 < time := NNReal.coe_pos.mp ht
  have hPoint (j : Fin n) : |N⁻¹*truncatedCauchyLabelDensity time ρ cutoff (((i:ℝ)-(j:ℝ))/N)| ≤
      shortRangeIndexCauchyEnvelope i width C j := by
    have hP := abs_iteratedDeriv_truncatedCauchyLabelDensity_le_time_profile ht' hρ hCut 0 (((i:ℝ)-(j:ℝ))/N)
    have hProfile : |truncatedCauchyLabelDensity time ρ cutoff (((i:ℝ)-(j:ℝ))/N)| ≤
        C*(time:ℝ)/((((i:ℝ)-(j:ℝ))/N)^2+(time:ℝ)^2) := by
      simpa only [C,a,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,one_mul,mul_one] using hP
    have hDist : ((i:ℝ)-(j:ℝ))^2 = (Nat.dist i.val j.val:ℝ)^2 := by
      rcases le_total i.val j.val with h | h
      · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
        ring
      · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hN.le)]
    refine (mul_le_mul_of_nonneg_left hProfile (inv_nonneg.mpr hN.le)).trans_eq ?_
    unfold shortRangeIndexCauchyEnvelope width
    rw [div_pow,hDist]
    have h₁ : 0 < (Nat.dist i.val j.val:ℝ)^2/N^2+(time:ℝ)^2 := by positivity
    have h₂ : 0 < (N*(time:ℝ))^2+(Nat.dist i.val j.val:ℝ)^2 := by positivity
    field_simp [hN.ne',h₁.ne',h₂.ne']
    ring
  have hEnv (j : Fin n) : 0 ≤ shortRangeIndexCauchyEnvelope i width C j := by
    unfold shortRangeIndexCauchyEnvelope
    positivity
  calc
    _ ≤ ∑ j ∈ s, shortRangeIndexCauchyEnvelope i width C j :=
      Finset.sum_le_sum (fun j _ => hPoint j)
    _ ≤ ∑ j, shortRangeIndexCauchyEnvelope i width C j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hEnv j)
    _ ≤ (C*Real.pi)*(1+1/width) := sum_shortRangeIndexCauchyEnvelope_le i hW hC.le
    _ ≤ (C*Real.pi)*(1+1) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((div_le_one hW).mpr hWidth)) (by positivity)
    _ = _ := by ring

/-- The exact LSY lattice normalization (N^{-1}p_{t₁}((i-j)/N))
has a uniform row bound at the original drift radius. -/
theorem exists_eventually_truncatedCauchyLabelDensity_native_rows {ρ : ℝ≥0} (hρ : 0 < ρ)
    {ω₁ ωℓ : ℝ} (hω₁ : 0 ≤ ω₁) (hGap : ω₁ < ωℓ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₁ := Real.toNNReal (N^(ω₁-1))
      let cutoff := Real.toNNReal (N^ωℓ*(N*(ρ:ℝ))⁻¹)
      ∀ (i : Fin n) (s : Finset (Fin n)),
        (∑ j ∈ s, |N⁻¹*truncatedCauchyLabelDensity t₁ ρ cutoff (((i:ℝ)-(j:ℝ))/N)|) ≤ R := by
  obtain ⟨R,hR,hRow⟩ := exists_sum_abs_truncatedCauchyLabelDensity_row_le hρ
  refine ⟨R,hR,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (ρ:ℝ) (sub_pos.mpr hGap)] with n hn hPower
  intro N t₁ cutoff i s
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ht : 0 ≤ N^(ω₁-1) := Real.rpow_nonneg hN.le _
  have hCut : 0 ≤ N^ωℓ*(N*(ρ:ℝ))⁻¹ := by positivity
  have hω : N*N^(ω₁-1) = N^ω₁ := by
    rw [Real.rpow_sub hN,Real.rpow_one]
    field_simp
  have hClock : 1 ≤ N*(t₁:ℝ) := by
    unfold t₁
    rw [Real.coe_toNNReal _ ht,hω]
    exact Real.one_le_rpow hN₁ hω₁
  have hTimeCutoff : t₁ ≤ cutoff := by
    apply NNReal.coe_le_coe.mp
    unfold t₁ cutoff
    rw [Real.coe_toNNReal _ ht,Real.coe_toNNReal _ hCut,← div_eq_mul_inv]
    apply (le_div_iff₀ (mul_pos hN (NNReal.coe_pos.mpr hρ))).mpr
    rw [show N^(ω₁-1)*(N*(ρ:ℝ)) = (N*N^(ω₁-1))*(ρ:ℝ) by ring,hω,mul_comm]
    have h := mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hN.le ω₁)
    rwa [← Real.rpow_add hN,sub_add_cancel] at h
  exact hRow t₁ cutoff i s hClock hTimeCutoff

end LevyProbe
