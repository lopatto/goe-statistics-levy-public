module

public import Gaussian.DeformedShiftT2NativeHeightScales
public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The combined inner–outer T2 residual at the original deformed clock. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter

namespace LevyProbe

/-- With the last independent increment clock at (9ω₁/5), the three
inner residuals and the outer Ward factor give a uniform negative
power in the growing characteristic window. The comparison clock q
can be the exact bounded-factor native preimage of the padded time. -/
theorem exists_eventually_deformedShiftT2_native_remainder_power
    {ω₁ δ σ A B C₀ U₀ V₀ R₀ : ℝ}
    (hω₁ : 0 < ω₁) (hδ : 0 ≤ δ) (hReserve : 3*δ+σ < ω₁/10)
    (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hU₀ : 0 ≤ U₀) (hV₀ : 0 ≤ V₀) (hR₀ : 0 ≤ R₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ω₃ := 9*ω₁/5
      let ell := 2*N^(4*δ-1)
      let t := N^(ω₃-1)
      ∀ q h s K U V R : ℝ, N^(ω₁-1) ≤ q → ell ≤ q → q ≤ t → t ≤ h → h ≤ 1 →
        |s| ≤ N^σ → 0 ≤ K → 0 ≤ U → 0 ≤ V → 0 ≤ R →
        K ≤ C₀*N^δ → U ≤ U₀*N^(2*δ) → V ≤ V₀*N^(2*δ) → R ≤ R₀*N^(3*δ) →
        (2*A*B^2*|s| * K)*Real.sqrt (t/N)*(10*A+4+Real.log (h/t))*
          (U*(Real.log (q/ell)+3)/q+V*(Real.log (h/q)+3)/t+6*R/(q*Real.sqrt (N*ell))) ≤ N^(-c) := by
  let c := (ω₁/10-(3*δ+σ))/4
  let Clog := 10*A+7
  let Ctotal := (2*A*B^2*C₀)*(U₀+V₀+6*R₀)
  have hc : 0 < c := div_pos (sub_pos.mpr hReserve) (by norm_num)
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogEv := hCast.eventually ((isLittleO_log_rpow_atTop hc).bound (by norm_num : 0 < (1:ℝ)/2))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hLogEv,
    eventually_shortRangeConstant_le_nat_rpow (2*Clog) hc,
    eventually_shortRangeConstant_le_nat_rpow Ctotal hc] with n hn hLogEv hClog hConst
  intro N ω₃ ell t q h s K U V R hqLo hEllQ hQT hTh hOne hs hK hU hV hR hKpow hUpow hVpow hRpow
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  obtain ⟨hEll,hq,ht,hLog₁,hLog₂,hLog₃,hNear,hQ,hT⟩ :=
    deformedShiftT2_native_height_scales hN₁ hω₁ hδ hqLo hEllQ hQT hTh hOne
  let L := Real.log N+Clog
  have hLogN : 0 ≤ Real.log N := Real.log_nonneg hN₁
  have hL₁ : 1 ≤ L := by unfold L Clog; linarith only [hA,hLogN]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hL : L ≤ N^c := by
    change ‖Real.log N‖ ≤ (1/2)*‖N^c‖ at hLogEv
    have h := (by
      simpa only [Real.norm_eq_abs,abs_of_nonneg hLogN,abs_of_nonneg (Real.rpow_nonneg hN.le c)] using hLogEv :
      Real.log N ≤ (1/2)*N^c)
    change 2*Clog ≤ N^c at hClog
    unfold L
    linarith only [h,hClog]
  have hPow (r : ℝ) : 0 ≤ N^r := Real.rpow_nonneg hN.le r
  have h₁ : Real.log (q/ell)+3 ≤ L := by unfold L Clog; linarith only [hLog₁.2,hA]
  have h₂ : Real.log (h/q)+3 ≤ L := by unfold L Clog; linarith only [hLog₂.2,hA]
  have h₃ : 10*A+4+Real.log (h/t) ≤ L := by unfold L Clog; linarith only [hLog₃.2]
  have hTermU : U*(Real.log (q/ell)+3)/q ≤ N^(2*δ)*L*(U₀/q) := by
    have hProd : U*(Real.log (q/ell)+3) ≤ (U₀*N^(2*δ))*L :=
      mul_le_mul hUpow h₁ (by linarith only [hLog₁.1]) (by positivity)
    exact (div_le_div_of_nonneg_right hProd hq.le).trans_eq (by ring)
  have hTermV : V*(Real.log (h/q)+3)/t ≤ N^(2*δ)*L*(V₀/t) := by
    have hProd : V*(Real.log (h/q)+3) ≤ (V₀*N^(2*δ))*L :=
      mul_le_mul hVpow h₂ (by linarith only [hLog₂.1]) (by positivity)
    exact (div_le_div_of_nonneg_right hProd ht.le).trans_eq (by ring)
  have hRoot : 0 < Real.sqrt (N*ell) := Real.sqrt_pos.mpr (mul_pos hN hEll)
  have hRscaled : R/Real.sqrt (N*ell) ≤ R₀*N^(2*δ) := calc
    _ ≤ (R₀*N^(3*δ))/Real.sqrt (N*ell) := div_le_div_of_nonneg_right hRpow hRoot.le
    _ = (R₀*N^(2*δ))*(N^δ/Real.sqrt (N*ell)) := by
      rw [← mul_div_assoc,mul_assoc,← Real.rpow_add hN,show 2*δ+δ=3*δ by ring]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hNear
  have hTermR : 6*R/(q*Real.sqrt (N*ell)) ≤ N^(2*δ)*L*(6*R₀/q) := calc
    _ = 6*(R/Real.sqrt (N*ell))/q := by simp only [div_eq_mul_inv,mul_inv]; ring
    _ ≤ (6*(R₀*N^(2*δ)))/q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRscaled (by norm_num)) hq.le
    _ ≤ ((6*(R₀*N^(2*δ)))/q)*L := le_mul_of_one_le_right (by positivity) hL₁
    _ = _ := by ring
  let W := Real.sqrt (t/N)
  let E := (2*A*B^2*|s| * K)*W*(10*A+4+Real.log (h/t))
  let I := U*(Real.log (q/ell)+3)/q+V*(Real.log (h/q)+3)/t+6*R/(q*Real.sqrt (N*ell))
  have hI : I ≤ N^(2*δ)*L*((U₀+6*R₀)/q+V₀/t) :=
    (add_le_add (add_le_add hTermU hTermV) hTermR).trans_eq (by ring)
  have hI₀ : 0 ≤ I := by
    have hlog₁ := hLog₁.1
    have hlog₂ := hLog₂.1
    unfold I
    positivity
  have hE : E ≤ (2*A*B^2*C₀)*N^(σ+δ)*W*L := by
    have hProd : |s| * K ≤ N^σ*(C₀*N^δ) :=
      mul_le_mul hs hKpow hK (hPow _)
    have hScale := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ 2*A*B^2)) (Real.sqrt_nonneg (t/N))
    have h3Pos : 0 ≤ 10*A+4+Real.log (h/t) := by linarith only [hA,hLog₃.1]
    unfold E
    refine (mul_le_mul ?_ h₃ h3Pos (by positivity :
      0 ≤ ((2*A*B^2)*(N^σ*(C₀*N^δ)))*W)).trans_eq ?_
    · simpa only [mul_assoc] using hScale
    · rw [Real.rpow_add hN]
      ring
  have hTime : (U₀+6*R₀)*(W/q)+V₀*(W/t) ≤ (U₀+V₀+6*R₀)*N^(-ω₁/10) :=
    (add_le_add (mul_le_mul_of_nonneg_left hQ (by positivity))
      (mul_le_mul_of_nonneg_left hT hV₀)).trans_eq (by ring)
  change E*I ≤ _
  calc
    _ ≤ ((2*A*B^2*C₀)*N^(σ+δ)*W*L)*(N^(2*δ)*L*((U₀+6*R₀)/q+V₀/t)) :=
      mul_le_mul hE hI hI₀ (by positivity)
    _ = ((2*A*B^2*C₀)*L^2*(N^(σ+δ)*N^(2*δ)))*((U₀+6*R₀)*(W/q)+V₀*(W/t)) := by ring
    _ ≤ ((2*A*B^2*C₀)*L^2*(N^(σ+δ)*N^(2*δ)))*((U₀+V₀+6*R₀)*N^(-ω₁/10)) :=
      mul_le_mul_of_nonneg_left hTime (by positivity)
    _ = Ctotal*L^2*N^(-(4*c)) := by
      unfold Ctotal
      calc
        _ = (2*A*B^2*C₀)*(U₀+V₀+6*R₀)*L^2*(N^(σ+δ)*N^(2*δ)*N^(-ω₁/10)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hN,← Real.rpow_add hN]
          congr 2
          unfold c
          ring
    _ ≤ N^c*(N^c)^2*N^(-(4*c)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hConst (pow_le_pow_left₀ hL₀ hL 2) (sq_nonneg _) (hPow _)) (hPow _)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN,← Real.rpow_add hN]
      congr 1
      push_cast
      ring

end LevyProbe
