module

public import Gaussian.DeformedShiftT2ExpectedWickCoefficientBudget
public import Gaussian.ShortRangeDuhamelPowerScales
import Gaussian.ShortRangeFiniteSpeedScales

/-! The paired Wick height cost decays after the final Fourier frequency factor. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- At the native mesoscopic height and longer smoothing time, the expected-to-free
Wick height error absorbs its squared logarithm and the external Fourier factor.
The bound is uniform in the chosen contour upper height and the frequency. -/
theorem eventually_deformedShiftT2ExpectedWick_scalar_power_le {ω C K : ℝ}
    (hω : 0 < ω) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n : ℝ)
      let δ := ω/200
      let ell := N^(5*δ-1)
      ∀ q t h U V s : ℝ, N^(ω-1) ≤ q → ell ≤ q → q ≤ h → h ≤ 1 →
        0 ≤ t → t ≤ N^(9*ω/5-1) →
        0 ≤ U → U ≤ K*N^(δ-1) → 0 ≤ V → V ≤ K*|s| / Real.sqrt (N*q) →
        |s| ≤ N^δ →
        C*|s| * (1+Real.log (h/ell))^2*
          (U*(1/q+Real.sqrt t/(q*Real.sqrt ell))+V*(Real.sqrt t/Real.sqrt q)) ≤ N^(-16*δ) := by
  let δ := ω/200
  have hδ : 0 < δ := by unfold δ; positivity
  have hδω : ω = 200*δ := by unfold δ; ring
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (12*C*K) hδ,
    eventually_shortRange_log_budget_le (C:=1) (show 0 < δ/2 by positivity) zero_le_one]
    with n hn hConst hLogN
  intro N δ' ell q t h U V s hq hEllQ hQh hh ht ht' hU hU' hV hV' hs
  change (n:ℝ)^(ω-1) ≤ q at hq
  change |s| ≤ N^δ at hs
  change U ≤ K*N^(δ-1) at hU'
  change C*|s| * (1+Real.log (h/ell))^2*
    (U*(1/q+Real.sqrt t/(q*Real.sqrt ell))+V*(Real.sqrt t/Real.sqrt q)) ≤ N^(-16*δ)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hEll : 0 < ell := Real.rpow_pos_of_pos hN _
  have hQ : 0 < q := hEll.trans_le hEllQ
  have hH : 0 < h := hQ.trans_le hQh
  have hInvQ : q⁻¹ ≤ N^(1-ω) := by
    calc
      _ ≤ (N^(ω-1))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN _) hq
      _ = _ := by rw [← Real.rpow_neg hN.le]; congr 1; ring
  have hInvEll : ell⁻¹ = N^(1-5*δ) := by
    change (N^(5*δ-1))⁻¹ = _
    rw [← Real.rpow_neg hN.le]; congr 1; ring
  have hEllRoot : (Real.sqrt ell)⁻¹ = N^((1-5*δ)/2) := by
    change (Real.sqrt (N^(5*δ-1)))⁻¹ = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le]
    congr 1
    ring
  have hTimeRoot : Real.sqrt t ≤ N^((9*ω/5-1)/2) := by
    refine (Real.sqrt_le_sqrt ht').trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
    congr 1
    ring
  have hQRoot : (Real.sqrt (N*q))⁻¹*(Real.sqrt q)⁻¹ = N^(- (1/2:ℝ))*q⁻¹ := by
    have hNRoot : (Real.sqrt N)⁻¹ = N^(- (1/2:ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hN.le]
    rw [Real.sqrt_mul hN.le, mul_inv, ← hNRoot, mul_assoc, ← mul_inv, Real.mul_self_sqrt hQ.le]
  have hR₁ : |s| * (U*(1/q)) ≤ K*N^(-18*δ) := by
    calc
      _ ≤ N^δ*((K*N^(δ-1))*N^(1-ω)) := by
        rw [one_div]
        gcongr
      _ = K*(N^δ*N^(δ-1)*N^(1-ω)) := by ring
      _ = K*N^(2*δ-ω) := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hN]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδω,hδ])) hK
  have hR₂ : |s| * (U*(Real.sqrt t/(q*Real.sqrt ell))) ≤ K*N^(-18*δ) := by
    calc
      _ ≤ N^δ*((K*N^(δ-1))*(N^((9*ω/5-1)/2)*(N^(1-ω)*N^((1-5*δ)/2)))) := by
        rw [div_eq_mul_inv,mul_inv,hEllRoot]
        gcongr
      _ = K*(N^δ*N^(δ-1)*N^((9*ω/5-1)/2)*N^(1-ω)*N^((1-5*δ)/2)) := by ring
      _ = K*N^(-ω/10-δ/2) := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδω,hδ])) hK
  have hR₃ : |s| * (V*(Real.sqrt t/Real.sqrt q)) ≤ K*N^(-18*δ) := by
    calc
      _ ≤ |s| * ((K*|s| / Real.sqrt (N*q))*(Real.sqrt t/Real.sqrt q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV' (by positivity)) (abs_nonneg _)
      _ = K*(|s| * |s| * Real.sqrt t)*((Real.sqrt (N*q))⁻¹*(Real.sqrt q)⁻¹) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ K*(N^δ*N^δ*N^((9*ω/5-1)/2))*(N^(-(1/2:ℝ))*N^(1-ω)) := by
        rw [hQRoot]
        gcongr
      _ = K*(N^δ*N^δ*N^((9*ω/5-1)/2)*N^(-(1/2:ℝ))*N^(1-ω)) := by ring
      _ = K*N^(-18*δ) := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN]
        congr 2
        linarith only [hδω]
  have hRaw : |s| * (U*(1/q+Real.sqrt t/(q*Real.sqrt ell))+V*(Real.sqrt t/Real.sqrt q)) ≤
      3*K*N^(-18*δ) := by
    calc
      _ = |s| * (U*(1/q))+|s| * (U*(Real.sqrt t/(q*Real.sqrt ell)))+
        |s| * (V*(Real.sqrt t/Real.sqrt q)) := by ring
      _ ≤ _ := by linarith only [hR₁,hR₂,hR₃]
  have hLogUpper : Real.log (h/ell) ≤ Real.log N := by
    refine Real.log_le_log (div_pos hH hEll) ?_
    calc
      _ ≤ 1/ell := div_le_div_of_nonneg_right hh hEll.le
      _ = N^(1-5*δ) := by rw [one_div,hInvEll]
      _ ≤ N := by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hN₁ (show 1-5*δ ≤ (1:ℝ) by linarith only [hδ]))
  have hLogLower : 0 ≤ Real.log (h/ell) :=
    Real.log_nonneg ((one_le_div₀ hEll).mpr (hEllQ.trans hQh))
  have hLgN : 1+Real.log N ≤ 2*N^(δ/2) := by
    simp only [one_mul,mul_one] at hLogN
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hN _)).mp hLogN
  have hLg : (1+Real.log (h/ell))^2 ≤ 4*N^δ := by
    calc
      _ ≤ (2*N^(δ/2))^2 := by
        gcongr
        exact (add_le_add (le_refl (1:ℝ)) hLogUpper).trans hLgN
      _ = 4*(N^(δ/2)*N^(δ/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hN,show δ/2+δ/2=δ by ring]
  calc
    _ = C*(1+Real.log (h/ell))^2*
      (|s| * (U*(1/q+Real.sqrt t/(q*Real.sqrt ell))+V*(Real.sqrt t/Real.sqrt q))) := by ring
    _ ≤ C*(4*N^δ)*(3*K*N^(-18*δ)) := by gcongr
    _ = (12*C*K)*(N^δ*N^(-18*δ)) := by ring
    _ = (12*C*K)*N^(-17*δ) := by rw [← Real.rpow_add hN,show δ+(-18*δ)= -17*δ by ring]
    _ ≤ N^δ*N^(-17*δ) := mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN,show δ+(-17*δ)= -16*δ by ring]

end LevyProbe
