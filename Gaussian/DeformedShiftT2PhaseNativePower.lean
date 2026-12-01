module

public import Gaussian.DeformedShiftT2NativeHeightScales
public import Gaussian.DeformedShiftRaisedContourHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The genuine phase error decays uniformly at the original two clocks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Real
open scoped NNReal

namespace LevyProbe

/-- Each phase coefficient retains its frequency power. The two source
clock differences and one height logarithm still leave a power gain. -/
theorem exists_eventually_deformedShiftT2_phase_native_power
    {δ ω₁ σ A B U₀ V₀ D₀ : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hσ : 0 ≤ σ)
    (hRateU : 2*σ+δ < ω₁/10) (hRateV : σ+2*δ < ω₁/2) (hRateD : 2*σ < 29)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU₀ : 0 ≤ U₀) (hV₀ : 0 ≤ V₀) (hD₀ : 0 ≤ D₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let q := (Real.toNNReal (M^(ω₁-1)/(N/M)):ℝ)
      let t := N^(9*ω₁/5-1)
      ∀ h s U V D : ℝ, q ≤ t → t ≤ h → h ≤ 1 → |s| ≤ N^σ →
        0 ≤ U → 0 ≤ V → 0 ≤ D →
        U ≤ U₀ * |s|^2*N^δ/q → V ≤ V₀ * |s| * N^(2*δ)/Real.sqrt (N*q) → D ≤ D₀ * |s|^2*N^(-29:ℝ) →
        2*B*(U*Real.sqrt (t/N)*(14*A+4+Real.log (h/t))+
          V*(2*A*Real.log (t/q)+4*A+2)+D*(Real.log (h/q)+3)) ≤ N^(-c) := by
  let m := min (ω₁/10-(2*σ+δ)) (min (ω₁/2-(σ+2*δ)) (29-2*σ))
  let c := m/4
  have hm : 0 < m := lt_min (sub_pos.mpr hRateU) (lt_min (sub_pos.mpr hRateV) (sub_pos.mpr hRateD))
  have hc : 0 < c := by unfold c; positivity
  have hm₁ : m ≤ ω₁/10-(2*σ+δ) := min_le_left _ _
  have hm₂ : m ≤ ω₁/2-(σ+2*δ) := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ 29-2*σ := (min_le_right _ _).trans (min_le_right _ _)
  have hδω : 5*δ ≤ ω₁ := by linarith only [hRateU,hσ,hω]
  let C := 2*B*(U₀*(14*A+5)+V₀*(6*A+2)+4*D₀)
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hNat.eventually ((isLittleO_log_rpow_atTop hc).bound (by norm_num : 0 < (1:ℝ)/2))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_deformedShift_native_raised_height hδ hδω,hLog,
    eventually_shortRangeConstant_le_nat_rpow 2 hc,eventually_shortRangeConstant_le_nat_rpow C hc]
    with n hn hHeight hLog hTwo hC
  intro N M q t h s U V D hQt hTh hH hs hU hV hD hUB hVB hDB
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hNM : N ≤ M := by unfold N M; exact_mod_cast (show n ≤ 2*n-1 by omega)
  have hM₂ : M ≤ 2*N := by unfold N M; exact_mod_cast (show 2*n-1 ≤ 2*n by omega)
  have hM := hN.trans_le hNM
  have hqEq : q = M^(ω₁-1)/(N/M) := Real.coe_toNNReal _ (by positivity)
  have hqLo : N^(ω₁-1) ≤ q := by
    rw [hqEq]
    exact (lsy_native_preimage_padded_power_bounds hN hNM hM₂ hω.le).1
  obtain ⟨_,hEllε,hεq⟩ := hHeight
  obtain ⟨_,hq,ht,_,hLogHq,hLogHt,_,hTq,_⟩ :=
    deformedShiftT2_native_height_scales hN₁ hω hδ.le hqLo (hEllε.trans hεq) hQt hTh hH
  have hLogTq : Real.log (t/q) ≤ Real.log N :=
    (Real.log_le_log (div_pos ht hq) (div_le_div_of_nonneg_right hTh hq.le)).trans hLogHq.2
  let L := Real.log N+1
  have hLog₀ : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hL : L ≤ N^c := by
    change ‖Real.log N‖ ≤ (1/2)*‖N^c‖ at hLog
    rw [Real.norm_of_nonneg hLog₀,Real.norm_of_nonneg (Real.rpow_nonneg hN.le _)] at hLog
    change (2:ℝ) ≤ N^c at hTwo
    unfold L
    linarith only [hLog,hTwo]
  have hS : |s|^2 ≤ N^(2*σ) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1
    push_cast
    ring
  have hSQ : N^(ω₁/2) ≤ Real.sqrt (N*q) := by
    have hEq : N*N^(ω₁-1) = N^ω₁ := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1
      ring
    refine le_trans ?_ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqLo hN.le))
    rw [hEq,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    rw [show ω₁*(1/2) = ω₁/2 by ring]
  have hU' : U*Real.sqrt (t/N) ≤ U₀*N^(-m) := calc
    _ ≤ (U₀ * |s|^2*N^δ/q)*Real.sqrt (t/N) := mul_le_mul_of_nonneg_right hUB (Real.sqrt_nonneg _)
    _ = U₀*(|s|^2*N^δ*(Real.sqrt (t/N)/q)) := by ring
    _ ≤ U₀*(N^(2*σ)*N^δ*N^(-ω₁/10)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hN.le _)) hTq (by positivity) (by positivity)) hU₀
    _ ≤ _ := by
      rw [← Real.rpow_add hN,← Real.rpow_add hN]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hm₁])) hU₀
  have hV' : V ≤ V₀*N^(-m) := calc
    _ ≤ V₀ * |s| * N^(2*δ)/Real.sqrt (N*q) := hVB
    _ ≤ V₀ * |s| * N^(2*δ)/N^(ω₁/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hSQ
    _ ≤ V₀*N^σ*N^(2*δ)/N^(ω₁/2) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hV₀) (by positivity)) (by positivity)
    _ = V₀*N^(σ+2*δ-ω₁/2) := by
      rw [mul_assoc V₀,mul_div_assoc,← Real.rpow_add hN,← Real.rpow_sub hN]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hm₂])) hV₀
  have hD' : D ≤ D₀*N^(-m) := calc
    _ ≤ D₀ * |s|^2*N^(-29:ℝ) := hDB
    _ ≤ D₀*(N^(2*σ)*N^(-29:ℝ)) := by
      rw [mul_assoc D₀]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS (by positivity)) hD₀
    _ ≤ _ := by
      rw [← Real.rpow_add hN]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hm₃])) hD₀
  have hUL : 14*A+4+Real.log (h/t) ≤ (14*A+5)*L := by
    unfold L
    nlinarith only [hLogHt.2,mul_nonneg hA hLog₀,hLog₀]
  have hVL : 2*A*Real.log (t/q)+4*A+2 ≤ (6*A+2)*L := by
    have h := mul_le_mul_of_nonneg_left hLogTq (show 0 ≤ 2*A by positivity)
    unfold L
    nlinarith only [h,mul_nonneg hA hLog₀,hLog₀,hA]
  have hDL : Real.log (h/q)+3 ≤ 4*L := by unfold L; linarith only [hLogHq.2,hLog₀]
  have hI₁ : 0 ≤ 14*A+4+Real.log (h/t) := by have := hLogHt.1; positivity
  have hI₂ : 0 ≤ 2*A*Real.log (t/q)+4*A+2 := by
    have := Real.log_nonneg ((one_le_div hq).2 hQt)
    positivity
  have hI₃ : 0 ≤ Real.log (h/q)+3 := by have := hLogHq.1; positivity
  calc
    _ ≤ 2*B*((U₀*N^(-m))*((14*A+5)*L)+
        (V₀*N^(-m))*((6*A+2)*L)+(D₀*N^(-m))*(4*L)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul hU' hUL hI₁ (by positivity)) (mul_le_mul hV' hVL hI₂ (by positivity)))
        (mul_le_mul hD' hDL hI₃ (by positivity))) (by positivity)
    _ = C*(N^(-m)*L) := by unfold C; ring
    _ ≤ C*(N^(-m)*N^c) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (by positivity))
      (by unfold C; positivity)
    _ ≤ N^c*(N^(-m)*N^c) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ N^(-c) := by
      rw [← Real.rpow_add hN,← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by unfold c; linarith only [hm])

end LevyProbe
