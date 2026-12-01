module

public import Gaussian.DeformedShiftT2NativeRemainderPower
public import Gaussian.LSYNativePaddedShiftClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original inner T2 estimate uses the exact padded profile in native units. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped NNReal

namespace LevyProbe

/-- Use the actual inverse-compressed profile of dimension (2N−1) to
bound the native T2 deletion residual. The eventual ordering of the
lower integration height and last independent increment follows
directly from the source exponent reserve. -/
theorem exists_eventually_deformedShiftT2_nativePreimage_remainder_power
    {ω₁ δ σ A B C₀ U₀ V₀ R₀ : ℝ}
    (hω₁ : 0 < ω₁) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hReserve : 3*δ+σ < ω₁/10)
    (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hU₀ : 0 ≤ U₀) (hV₀ : 0 ≤ V₀) (hR₀ : 0 ≤ R₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let q := (Real.toNNReal (M^(ω₁-1)/(N/M)):ℝ)
      let ell := 2*N^(4*δ-1)
      let t := N^(9*ω₁/5-1)
      0 < ell ∧ ell ≤ q ∧ q ≤ t ∧
      ∀ h s K U V R : ℝ, t ≤ h → h ≤ 1 →
        |s| ≤ N^σ → 0 ≤ K → 0 ≤ U → 0 ≤ V → 0 ≤ R →
        K ≤ C₀*N^δ → U ≤ U₀*N^(2*δ) → V ≤ V₀*N^(2*δ) → R ≤ R₀*N^(3*δ) →
        (2*A*B^2*|s| * K)*Real.sqrt (t/N)*(10*A+4+Real.log (h/t))*
          (U*(Real.log (q/ell)+3)/q+V*(Real.log (h/q)+3)/t+6*R/(q*Real.sqrt (N*ell))) ≤ N^(-c) := by
  obtain ⟨c,hc,hPower⟩ := exists_eventually_deformedShiftT2_native_remainder_power (B:=B)
    hω₁ hδ hReserve hA hC₀ hU₀ hV₀ hR₀
  have hLowGap : 0 < ω₁-4*δ := by linarith only [hω₁,hσ,hReserve]
  have hHighGap : 0 < 9*ω₁/5-ω₁ := by linarith only [hω₁]
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hPower,
    eventually_shortRangeConstant_le_nat_rpow 2 hLowGap,
    eventually_shortRangeConstant_le_nat_rpow ((2:ℝ)^ω₁) hHighGap]
    with n hn hPower hLow hHigh
  intro N M q ell t
  have hN : 0 < N := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
  have hNM : N ≤ M := by unfold N M; exact_mod_cast (show n ≤ 2*n-1 by omega)
  have hM₂ : M ≤ 2*N := by unfold N M; exact_mod_cast (show 2*n-1 ≤ 2*n by omega)
  have hM := hN.trans_le hNM
  have hqEq : q = M^(ω₁-1)/(N/M) := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hqLo,hqHi⟩ := lsy_native_preimage_padded_power_bounds hN hNM hM₂ hω₁.le
  have hqLo' : N^(ω₁-1) ≤ q := by rw [hqEq]; exact hqLo
  have hEll : 0 < ell := by unfold ell; positivity
  have hEllQ : ell ≤ q := by
    apply le_trans _ hqLo'
    unfold ell
    calc
      _ ≤ N^(ω₁-4*δ)*N^(4*δ-1) :=
        mul_le_mul_of_nonneg_right hLow (Real.rpow_nonneg hN.le _)
      _ = N^(ω₁-1) := by rw [← Real.rpow_add hN]; congr 1; ring
  have hQT : q ≤ t := by
    rw [hqEq]
    refine hqHi.trans ?_
    calc
      _ ≤ N^(9*ω₁/5-ω₁)*N^(ω₁-1) :=
        mul_le_mul_of_nonneg_right hHigh (Real.rpow_nonneg hN.le _)
      _ = _ := by unfold t; rw [← Real.rpow_add hN]; congr 1; ring
  refine ⟨hEll,hEllQ,hQT,?_⟩
  intro h s K U V R hTh hH hs hK hU hV hR hKpow hUpow hVpow hRpow
  exact hPower q h s K U V R hqLo' hEllQ hQT hTh hH hs hK hU hV hR hKpow hUpow hVpow hRpow

end LevyProbe
