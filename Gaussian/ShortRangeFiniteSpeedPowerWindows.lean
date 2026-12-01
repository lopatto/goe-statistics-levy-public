module

public import Gaussian.ShortRangeDuhamelPowerScales
public import Gaussian.ShortRangeOmittedScales
import Mathlib.Tactic.FieldSimp

/-! Integer rank margins and real time windows in the original finite-speed cutoff. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

private theorem eventually_finiteSpeed_mul_nat_rpow_le (K : ℝ) {p q : ℝ} (h : p < q) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^p ≤ (n:ℝ)^q := by
  filter_upwards [eventually_shortRangeConstant_le_nat_rpow K (sub_pos.mpr h),
    eventually_ge_atTop (1:ℕ)] with n hn hN
  have hN₀ : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hMul := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hN₀.le p)
  rwa [← Real.rpow_add hN₀,sub_add_cancel] at hMul

/-- The inner rigidity width, interaction range, propagation distance, and outer guard
may all be rounded down at their original power scales. The factor (1/(8(C+1)))
in the target distance gives space for the anchor rigidity error and for the floor in the
propagation distance. -/
theorem eventually_shortRange_finiteSpeed_power_windows {δ ζ b ε k g C : ℝ}
    (hδ : 0 ≤ δ) (hδζ : δ < ζ) (hζb : ζ ≤ b) (hε : 0 < ε)
    (hbk : b+ε < k) (hkg : k < g) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let r := ⌊N^ζ⌋₊
      let R := ⌊N^b⌋₊
      let d := ⌊N^(b+ε)⌋₊
      let guard := ⌊N^g⌋₊
      let W := N^(ε/2)
      let E := N^δ/N
      let halfWidth := N^k/N
      let targetSeparation := (R:ℝ)*W^2/(8*(C+1)*N)
      0 < R ∧ r ≤ R ∧ d ≤ guard ∧ 1 ≤ W ∧ 0 < targetSeparation ∧
        4*N*C*E ≤ (r:ℝ) ∧ E ≤ (R:ℝ)/N ∧
        N*C*(targetSeparation+E) ≤ (d:ℝ) ∧
        N*C*(halfWidth+(R:ℝ)/N+1/N+E) ≤ (guard:ℝ) ∧
        targetSeparation ≤ halfWidth ∧ C+2 ≤ 2*W ∧ E ≤ (R:ℝ)*W/N := by
  have hζ : 0 < ζ := hδ.trans_lt hδζ
  have hb : 0 < b := hζ.trans_le hζb
  have hbe : 0 < b+ε := by linarith only [hb,hε]
  have hk : 0 < k := hbe.trans hbk
  have hg : 0 < g := hk.trans hkg
  have hδbe : δ < b+ε := by linarith only [hδζ,hζb,hε]
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 2 hζ,
    eventually_shortRangeConstant_le_nat_rpow 2 hbe,
    eventually_shortRangeConstant_le_nat_rpow 2 hg,
    eventually_finiteSpeed_mul_nat_rpow_le (8*C) hδζ,
    eventually_finiteSpeed_mul_nat_rpow_le 2 hδζ,
    eventually_finiteSpeed_mul_nat_rpow_le (8*C) hδbe,
    eventually_finiteSpeed_mul_nat_rpow_le (8*C) hkg,
    eventually_shortRangeConstant_le_nat_rpow ((C+2)/2) (half_pos hε)] with
      n hn hnζ hnde hng hInner hRig hError hGuard hWLarge
  let N : ℝ := n
  let r := ⌊N^ζ⌋₊
  let R := ⌊N^b⌋₊
  let d := ⌊N^(b+ε)⌋₊
  let guard := ⌊N^g⌋₊
  let W := N^(ε/2)
  let E := N^δ/N
  let halfWidth := N^k/N
  let targetSeparation := (R:ℝ)*W^2/(8*(C+1)*N)
  change 0 < R ∧ r ≤ R ∧ d ≤ guard ∧ 1 ≤ W ∧ 0 < targetSeparation ∧
    4*N*C*E ≤ (r:ℝ) ∧ E ≤ (R:ℝ)/N ∧ N*C*(targetSeparation+E) ≤ (d:ℝ) ∧
    N*C*(halfWidth+(R:ℝ)/N+1/N+E) ≤ (guard:ℝ) ∧
    targetSeparation ≤ halfWidth ∧ C+2 ≤ 2*W ∧ E ≤ (R:ℝ)*W/N
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hDen : 0 < 8*(C+1) := by positivity
  have hRupper : (R:ℝ) ≤ N^b := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hRlow : N^ζ/2 ≤ (r:ℝ) := half_le_natFloor_of_two_le hnζ
  have hDlow : N^(b+ε)/2 ≤ (d:ℝ) := half_le_natFloor_of_two_le hnde
  have hGlow : N^g/2 ≤ (guard:ℝ) := half_le_natFloor_of_two_le hng
  have hrR : r ≤ R := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ hζb)
  have hdG : d ≤ guard := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ (hbk.trans hkg).le)
  have hR : 0 < R := by
    have hPositive : 0 < (r:ℝ) := (half_pos (Real.rpow_pos_of_pos hN ζ)).trans_le hRlow
    exact (by exact_mod_cast hPositive : 0 < r).trans_le hrR
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
  have hW : 1 ≤ W := Real.one_le_rpow hN₁ (half_pos hε).le
  have hWsq : W^2 = N^ε := by
    rw [show W = N^(ε/2) from rfl,← Real.rpow_natCast,← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  have hT : 0 < targetSeparation := by dsimp only [targetSeparation]; positivity
  have hTC : N*C*targetSeparation = C/(8*(C+1))*((R:ℝ)*N^ε) := by
    dsimp only [targetSeparation]
    rw [hWsq]
    field_simp
  have hTE : N*C*E = C*N^δ := by
    dsimp only [E]
    field_simp
  have hRrig : N^δ ≤ (R:ℝ) := by
    have h₁ : N^δ ≤ (r:ℝ) := by
      change 2*N^δ ≤ N^ζ at hRig
      linarith only [hRig,hRlow]
    exact h₁.trans (by exact_mod_cast hrR)
  have hRW : (R:ℝ)*N^ε ≤ N^(b+ε) := by
    rw [Real.rpow_add hN]
    exact mul_le_mul_of_nonneg_right hRupper (Real.rpow_nonneg hN.le _)
  have hFrac : C/(8*(C+1)) ≤ 1/8 := (div_le_iff₀ hDen).2 (by ring_nf; linarith)
  have hTBelow : targetSeparation ≤ halfWidth := by
    dsimp only [targetSeparation,halfWidth]
    rw [hWsq]
    apply (div_le_div_iff₀ (mul_pos hDen hN) hN).2
    have hDenOne : 1 ≤ 8*(C+1) := by linarith
    have hPow := Real.rpow_le_rpow_of_exponent_le hN₁ hbk.le
    calc
      _ ≤ N^(b+ε)*N := mul_le_mul_of_nonneg_right hRW hN.le
      _ ≤ (N^k)*N := mul_le_mul_of_nonneg_right hPow hN.le
      _ ≤ _ := by nlinarith only
          [mul_nonneg (sub_nonneg.mpr hDenOne) (mul_nonneg (Real.rpow_nonneg hN.le k) hN.le)]
  refine ⟨hR,hrR,hdG,hW,hT,?_,?_,?_,?_,hTBelow,?_,?_⟩
  · have hFour : 4*N*C*E = 4*(C*N^δ) := by
      rw [← hTE]
      ring
    rw [hFour]
    change (8*C)*N^δ ≤ N^ζ at hInner
    linarith only [hInner,hRlow]
  · exact div_le_div_of_nonneg_right hRrig hN.le
  · rw [mul_add,hTC,hTE]
    have hTpart : C/(8*(C+1))*((R:ℝ)*N^ε) ≤ N^(b+ε)/8 := calc
      _ ≤ (1/8)*((R:ℝ)*N^ε) := mul_le_mul_of_nonneg_right hFrac (by positivity)
      _ ≤ (1/8)*N^(b+ε) := mul_le_mul_of_nonneg_left hRW (by norm_num)
      _ = _ := by ring
    change (8*C)*N^δ ≤ N^(b+ε) at hError
    have hPower := Real.rpow_nonneg hN.le (b+ε)
    linarith only [hTpart,hError,hDlow,hPower]
  · have hEq : N*C*(halfWidth+(R:ℝ)/N+1/N+E) =
        C*(N^k+(R:ℝ)+1+N^δ) := by
      dsimp only [halfWidth,E]
      field_simp
    rw [hEq]
    have hRk : (R:ℝ) ≤ N^k :=
      hRupper.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hbk,hε]))
    have hδk : N^δ ≤ N^k :=
      Real.rpow_le_rpow_of_exponent_le hN₁ (hδbe.trans hbk).le
    have hkOne : 1 ≤ N^k := Real.one_le_rpow hN₁ hk.le
    have hSum : N^k+(R:ℝ)+1+N^δ ≤ 4*N^k := by
      linarith only [hRk,hδk,hkOne]
    have hFour := mul_le_mul_of_nonneg_left hSum hC.le
    change (8*C)*N^k ≤ N^g at hGuard
    linarith only [hFour,hGuard,hGlow]
  · change (C+2)/2 ≤ W at hWLarge
    linarith only [hWLarge]
  · apply div_le_div_of_nonneg_right _ hN.le
    exact hRrig.trans (le_mul_of_one_le_right hR₀.le hW)

end LevyProbe
