module

public import Gaussian.ShortRangeComparisonNativeRankWindows
public import Gaussian.ShortRangeIndexSobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The observation, initial-displacement and kernel windows for homogenization. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set

namespace LevyProbe

/-- The near displacement truncation can have its own strict exponent
between the observation scale and the cutoff scale. Its intermediate
row lies beyond the tiny-kernel separation at every elapsed long time. -/
theorem eventually_shortRangeComparison_homogeneous_ranks
    {ω₁ ωℓ ωA εb εcut εB η : ℝ} (hω₁ : 0 < ω₁) (hεb : 0 ≤ εb)
    (hεcut : εb < εcut) (hCut : ω₁+εcut < ωℓ) (hSource : ω₁+εcut ≤ ωA-εB)
    (hThreshold : 3*η < εcut) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ell := ⌊N^ωℓ⌋₊
      let obs := ⌊N^(ω₁+εb)⌋₊
      let near := ⌊N^(ω₁+εcut)⌋₊
      let radius := ⌊N^(ω₁+εcut)/4⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      let G := N^η
      let t₁ := N^(ω₁-1)
      obs ≤ near ∧ near ≤ sourceWidth ∧ obs+near ≤ ell/10 ∧
        0 < radius ∧ obs+radius ≤ near ∧ N^(ω₁+εcut)/8 ≤ (radius:ℝ) ∧
        G^3*(N*(2*t₁)) ≤ (radius:ℝ) ∧
        ∀ center : Fin n, near ≤ center.val → center.val+near < n → (shortRangeIndexBlock center near).card ≤ 3*near := by
  have hCutPos := hεb.trans_lt hεcut
  have hNearPos : 0 < ω₁+εcut := add_pos hω₁ hCutPos
  have hEllPos := hNearPos.trans hCut
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_shortRangeConstant_le_nat_rpow 8 hNearPos,
    eventually_shortRangeConstant_le_nat_rpow 2 hEllPos,
    eventually_shortRangeConstant_le_nat_rpow 40 (sub_pos.mpr hCut),
    eventually_shortRangeConstant_le_nat_rpow 4 (sub_pos.mpr hεcut),
    eventually_shortRangeConstant_le_nat_rpow 16 (sub_pos.mpr hThreshold)]
    with n hn hNearPower hEllPower hGapPower hObsPower hThresholdPower
  intro N ell obs near radius sourceWidth G t₁
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN := zero_lt_one.trans_le hN₁
  let P := N^(ω₁+εcut)
  have hP : 8 ≤ P := hNearPower
  have hP₀ : 0 < P := Real.rpow_pos_of_pos hN _
  have hObs : obs ≤ near := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ (add_le_add le_rfl hεcut.le))
  have hSrc : near ≤ sourceWidth := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ hSource)
  have hNearLo : P/2 ≤ (near:ℝ) := by
    have h := Nat.lt_floor_add_one P
    linarith only [h,hP]
  have hNearHi : (near:ℝ) ≤ P := Nat.floor_le hP₀.le
  have hRadiusLo : P/8 ≤ (radius:ℝ) := by
    have h := Nat.lt_floor_add_one (P/4)
    linarith only [h,hP]
  have hRadiusHi : (radius:ℝ) ≤ P/4 := Nat.floor_le (by positivity)
  have hRadius₀ : 0 < radius := Nat.cast_pos.mp ((by positivity : 0 < P/8).trans_le hRadiusLo)
  have hObsHi : (obs:ℝ) ≤ P/4 := by
    have q := mul_le_mul_of_nonneg_right hObsPower (Real.rpow_nonneg hN.le (ω₁+εb))
    change 4*N^(ω₁+εb) ≤ N^(εcut-εb)*N^(ω₁+εb) at q
    rw [← Real.rpow_add hN,show εcut-εb+(ω₁+εb)=ω₁+εcut by ring] at q
    have h := Nat.floor_le (Real.rpow_nonneg hN.le (ω₁+εb))
    unfold P
    linarith only [q,h]
  have hBuffer : obs+radius ≤ near := by
    have h : (obs:ℝ)+(radius:ℝ) ≤ (near:ℝ) := by linarith only [hObsHi,hRadiusHi,hNearLo]
    exact_mod_cast h
  have hEllLo : N^ωℓ/2 ≤ (ell:ℝ) := by
    have h := Nat.lt_floor_add_one (N^ωℓ)
    change 2 ≤ N^ωℓ at hEllPower
    linarith only [h,hEllPower]
  have hNearSmall : obs+near ≤ ell/10 := by
    have q := mul_le_mul_of_nonneg_right hGapPower hP₀.le
    change 40*P ≤ N^(ωℓ-(ω₁+εcut))*P at q
    unfold P at q
    rw [← Real.rpow_add hN,sub_add_cancel] at q
    have ho : (obs:ℝ) ≤ (near:ℝ) := by exact_mod_cast hObs
    have hh : 10*((obs:ℝ)+(near:ℝ)) ≤ (ell:ℝ) := by unfold P at hNearHi; linarith only [q,ho,hNearHi,hEllLo]
    have hh' : 10*(obs+near) ≤ ell := by exact_mod_cast hh
    omega
  have hThreshold' : G^3*(N*(2*t₁)) ≤ (radius:ℝ) := by
    have hG : G^3 = N^(3*η) := by
      unfold G
      rw [← Real.rpow_mul_natCast hN.le,show η*((3:ℕ):ℝ)=3*η by push_cast; ring]
    have hTime : N*(2*t₁) = 2*N^ω₁ := by
      unfold t₁
      rw [mul_left_comm]
      congr 1
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN,show (1:ℝ)+(ω₁-1)=ω₁ by ring]
    have q := mul_le_mul_of_nonneg_right hThresholdPower (Real.rpow_nonneg hN.le (ω₁+3*η))
    change 16*N^(ω₁+3*η) ≤ N^(εcut-3*η)*N^(ω₁+3*η) at q
    rw [← Real.rpow_add hN,show εcut-3*η+(ω₁+3*η)=ω₁+εcut by ring] at q
    calc
      _ = 2*N^(ω₁+3*η) := by rw [hG,hTime,mul_left_comm,← Real.rpow_add hN,add_comm (3*η) ω₁]
      _ ≤ P/8 := by unfold P; linarith only [q]
      _ ≤ _ := hRadiusLo
  refine ⟨hObs,hSrc,hNearSmall,hRadius₀,hBuffer,hRadiusLo,hThreshold',?_⟩
  intro center hL hR
  rw [card_shortRangeIndexBlock center near hL hR]
  omega

end LevyProbe
