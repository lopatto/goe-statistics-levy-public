module

public import Gaussian.LSYPaddedEndpointSupportBand

/-! The same rigid rank bracket contains the test after the small random microscopic shift. -/

@[expose] public section

noncomputable section

open Filter Topology

namespace LevyProbe

/-- A microscopic shift smaller than the active rank scale can be absorbed
into the rigidity error before applying the original compact-test
support bracket. The label endpoints themselves are unchanged. -/
theorem eventually_lsy_endpoint_support_bracket_with_shift
    {q ξ β d D M C S margin : ℝ} (hq : 0 < q) (hξ : ξ < q) (hβ : β < q)
    (hd : 0 < d) (hD : 0 < D) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let k := (⌊N^q⌋₊:ℝ)
      ∀ ρ E γ₀ γL γU xL xU shift : ℝ, d ≤ ρ → ρ ≤ M →
        |N*ρ*(γ₀-E)| ≤ C → |shift| ≤ N^β →
        k/(N*D) ≤ γ₀-γL → k/(N*D) ≤ γU-γ₀ →
        |xL-γL| ≤ N^(ξ-1) → |xU-γU| ≤ N^(ξ-1) →
        N*ρ*(xL-E)+shift < -S-margin ∧ S+margin < N*ρ*(xU-E)+shift := by
  let a := max ξ β
  let v := (a+q)/2
  have haq : a < q := max_lt hξ hβ
  have hav : a < v := by unfold v; linarith only [haq]
  have hvq : v < q := by unfold v; linarith only [haq]
  have hNlim : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hSmall := ((tendsto_rpow_atTop (sub_pos.mpr hav)).comp hNlim).eventually_ge_atTop (1+d⁻¹)
  filter_upwards [hSmall,eventually_lsy_padded_endpoint_support_bracket
    (C:=C) (S:=S) (ε:=margin) hq hvq hd hD hM] with n hSmall hBracket
  intro N k ρ E γ₀ γL γU xL xU shift hρD hρM hCenter hShift hL hU hRigL hRigU
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hρ : 0 < ρ := hd.trans_le hρD
  have hScale : 0 < N*ρ := mul_pos hN hρ
  have hScaledShift : |shift/(N*ρ)| ≤ d⁻¹*N^(β-1) := by
    rw [abs_div,abs_of_pos hScale]
    calc
      _ ≤ N^β/(N*ρ) := div_le_div_of_nonneg_right hShift hScale.le
      _ = ρ⁻¹*N^(β-1) := by rw [Real.rpow_sub hN,Real.rpow_one]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hd hρD) (Real.rpow_nonneg hN.le _)
  have hSmall' : 1+d⁻¹ ≤ N^(v-a) := hSmall
  have hAbsorb : (1+d⁻¹)*N^(a-1) ≤ N^(v-1) := by
    have h := mul_le_mul_of_nonneg_left hSmall' (Real.rpow_nonneg hN.le (a-1))
    rw [← Real.rpow_add hN,show (a-1)+(v-a)=v-1 by ring,mul_comm] at h
    exact h
  have hShifted (x γ : ℝ) (h : |x-γ| ≤ N^(ξ-1)) : |x+shift/(N*ρ)-γ| ≤ N^(v-1) := by
    rw [show x+shift/(N*ρ)-γ=(x-γ)+shift/(N*ρ) by ring]
    calc
      _ ≤ |x-γ|+|shift/(N*ρ)| := abs_add_le _ _
      _ ≤ N^(ξ-1)+d⁻¹*N^(β-1) := add_le_add h hScaledShift
      _ ≤ N^(a-1)+d⁻¹*N^(a-1) := add_le_add
        (Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right (le_max_left ξ β) 1))
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right (le_max_right ξ β) 1)) (inv_nonneg.mpr hd.le))
      _ = (1+d⁻¹)*N^(a-1) := by ring
      _ ≤ _ := hAbsorb
  have hResult := hBracket ρ E γ₀ γL γU (xL+shift/(N*ρ)) (xU+shift/(N*ρ)) hρD hρM hCenter
    hL hU (hShifted xL γL hRigL) (hShifted xU γU hRigU)
  have hEq (x : ℝ) : N*ρ*(x+shift/(N*ρ)-E) = N*ρ*(x-E)+shift := by
    rw [show x+shift/(N*ρ)-E = (x-E)+shift/(N*ρ) by ring,mul_add,mul_div_cancel₀ _ hScale.ne']
  rwa [hEq,hEq] at hResult

end LevyProbe
