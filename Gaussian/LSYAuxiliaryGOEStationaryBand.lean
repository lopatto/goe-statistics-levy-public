module

public import Gaussian.LSYAuxiliaryGOEFourierComparison
public import Gaussian.GOEFourierCentralLabels
public import Gaussian.TruncatedCauchyGridProfile
public import Gaussian.ShortRangeDuhamelPowerScales

/-! Normalize the selected auxiliary GOE row before observing the canonical Fourier tuples. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- The canonical Fourier region is contained in the actual symmetric
row window after the single rank difference of its center is absorbed. -/
theorem eventually_lsy_goeCanonicalBand_rank_le
    {q εobs : ℝ} (hq : 0 ≤ q) (hqε : q < εobs) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
      ∀ k : ℕ, ∀ j ∈ goeCentralLabelTuples (n+1) k ⌊N^q⌋₊, ∀ i,
        |(j i:ℝ)-(i₀:ℝ)| ≤ N^εobs := by
  have hLarge := (tendsto_add_atTop_nat 1).eventually
    (eventually_shortRangeConstant_le_nat_rpow 2 (sub_pos.mpr hqε))
  filter_upwards [hLarge] with n hLarge
  intro N i₀ k j hj i
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hN := zero_lt_one.trans_le hN₁
  let m := ⌊N^q⌋₊
  have hj' : (n+1)/2 ≤ (j i).val+m ∧ (j i).val ≤ (n+1)/2+m := (Finset.mem_filter.mp hj).2 i
  have hDist : Nat.dist (j i).val i₀.val ≤ m+1 := by
    unfold Nat.dist
    change (j i).val-n/2+(n/2-(j i).val) ≤ m+1
    omega
  have hAbs := abs_flatParticleGrid_sub 0 1 (by norm_num) (j i) i₀
  simp only [flatParticleGrid,mul_one,zero_add,one_mul] at hAbs
  rw [hAbs]
  have hm : (m:ℝ) ≤ N^q := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hGap : (2:ℝ) ≤ N^(εobs-q) := hLarge
  have hPower : N^q+1 ≤ N^εobs := by
    have he : N^q*N^(εobs-q) = N^εobs := by
      rw [← Real.rpow_add hN,show q+(εobs-q)=εobs by ring]
    have hProd := mul_le_mul_of_nonneg_left hGap (Real.rpow_nonneg hN.le q)
    rw [he] at hProd
    linarith only [Real.one_le_rpow hN₁ hq,hProd]
  calc
    _ ≤ (m:ℝ)+1 := by exact_mod_cast hDist
    _ ≤ N^q+1 := add_le_add hm le_rfl
    _ ≤ _ := hPower

/-- Division by the deterministic additive-flow factor preserves the
native row comparison on the canonical Fourier band. Its exponent is
chosen before the smaller power of the band. The statement applies
pointwise on the actual common good set from the auxiliary comparison. -/
theorem eventually_lsy_auxiliaryGOE_stationary_central_row
    {d ω₁ εobs C : ℝ} (hd : 0 < d) (hObs : εobs+ω₁ < 1) (hC : 0 ≤ C) :
    let r := min d (1-ω₁-εobs)
    0 < r ∧ ∀ q : ℝ, 0 ≤ q → q < εobs → ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
      ∀ h ρ : ℝ, 0 ≤ h → h ≤ 2*N^(ω₁-1) →
      ∀ (Z Y : Fin (n+1) → ℝ) (shift : ℝ),
      (∀ i : Fin (n+1), |(i:ℝ)-(i₀:ℝ)| ≤ N^εobs →
        |N*ρ*Z i-(N*ρ*Y i+shift)| ≤ N^(-d) ∧ |N*ρ*Z i| ≤ C*N^εobs) →
      ∀ k : ℕ, ∀ j ∈ goeCentralLabelTuples (n+1) k ⌊N^q⌋₊, ∀ i,
        |N*ρ*(Z (j i)/dysonOUScale h)-(N*ρ*Y (j i)+shift)| ≤ (1+C)*N^(-r) := by
  intro r
  have hR : 0 < 1-ω₁-εobs := by linarith only [hObs]
  refine ⟨lt_min hd hR,?_⟩
  intro q hq hqε
  filter_upwards [eventually_lsy_goeCanonicalBand_rank_le hq hqε] with n hRank
  intro N i₀ h ρ hh hhUp Z Y shift hRow k j hj i
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hN := zero_lt_one.trans_le hN₁
  obtain ⟨hErr,hAmp⟩ := hRow (j i) (hRank k j hj i)
  have hR₁ : r ≤ d := min_le_left _ _
  have hR₂ : r ≤ 1-ω₁-εobs := min_le_right _ _
  have hTime : (C*N^εobs)*h/2 ≤ C*N^(-r) := by
    have hBase : 0 ≤ C*N^εobs := mul_nonneg hC (Real.rpow_nonneg hN.le _)
    calc
      _ ≤ (C*N^εobs)*(2*N^(ω₁-1))/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhUp hBase) (by norm_num)
      _ = C*(N^εobs*N^(ω₁-1)) := by ring
      _ = C*N^(-(1-ω₁-εobs)) := by
        rw [← Real.rpow_add hN,show εobs+(ω₁-1)=-(1-ω₁-εobs) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hR₂)) hC
  rw [← mul_div_assoc]
  refine (abs_stationaryUnfolding_sub_of_additive hh hAmp hErr).trans ?_
  exact (add_le_add (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hR₁)) hTime).trans_eq (by ring)

end LevyProbe
