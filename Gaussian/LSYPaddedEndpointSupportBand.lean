module

public import Gaussian.ShortRangeOmittedScales
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The compact fixed-energy observables see only a subpolynomial rank band. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- Two rigid labels at a rank displacement strictly larger than
the rigidity error eventually bracket the compact microscopic support,
even when the energy is shifted by a bounded microscopic amount. -/
theorem eventually_lsy_padded_endpoint_support_bracket
    {q ξ d D M C S ε : ℝ} (hq : 0 < q) (hGap : ξ < q)
    (hd : 0 < d) (hD : 0 < D) (hM : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let k := (⌊N^q⌋₊:ℝ)
      ∀ ρ E γ₀ γL γU xL xU : ℝ, d ≤ ρ → ρ ≤ M →
        |N*ρ*(γ₀-E)| ≤ C →
        k/(N*D) ≤ γ₀-γL → k/(N*D) ≤ γU-γ₀ →
        |xL-γL| ≤ N^(ξ-1) → |xU-γU| ≤ N^(ξ-1) →
        N*ρ*(xL-E) < -S-ε ∧ S+ε < N*ρ*(xU-E) := by
  let c := d/(2*D)
  have hc : 0 < c := by unfold c; positivity
  have hNlimit : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hGrow := (tendsto_rpow_atTop hq).comp hNlimit
  have hRatio := (tendsto_rpow_neg_atTop (sub_pos.mpr hGap)).comp hNlimit
  filter_upwards [hGrow.eventually_ge_atTop (2:ℝ),
    (hGrow.const_mul_atTop (half_pos hc)).eventually_gt_atTop (C+S+ε),
    hRatio.eventually_lt_const (show 0 < c/(2*(M+1)) by positivity)]
    with n hBig hConst hSmall
  intro N k ρ E γ₀ γL γU xL xU hρd hρM hCenter hLeft hRight hRigL hRigU
  have hN : 0 < N := by unfold N; positivity
  have hρ : 0 < ρ := hd.trans_le hρd
  have h2 : 2 ≤ N^q := hBig
  have hk : N^q/2 ≤ k := half_le_natFloor_of_two_le h2
  have hNq : 0 < N^q := Real.rpow_pos_of_pos hN _
  have hSmall' : N^(ξ-q) < c/(2*(M+1)) := by simpa only [Function.comp_apply,neg_sub] using hSmall
  have hWeight : M*N^ξ ≤ (c/2)*N^q := by
    have hA : M*N^(ξ-q) ≤ c/2 := by
      calc
        _ ≤ (M+1)*N^(ξ-q) := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hN.le _)
        _ ≤ (M+1)*(c/(2*(M+1))) :=
          mul_le_mul_of_nonneg_left hSmall'.le (by positivity)
        _ = _ := by field_simp [show M+1 ≠ 0 by positivity]
    have h := mul_le_mul_of_nonneg_right hA hNq.le
    rw [mul_assoc,← Real.rpow_add hN,sub_add_cancel] at h
    exact h
  have hMargin : C+S+ε+M*N^ξ < c*N^q := by
    have h : C+S+ε < (c/2)*N^q := hConst
    linarith only [h,hWeight]
  let a := N*ρ
  have ha : 0 ≤ a := mul_nonneg hN.le hρ.le
  have hScaledGap : c*N^q ≤ a*(k/(N*D)) := by
    have hAlg : a*(k/(N*D)) = (ρ/D)*k := by unfold a; field_simp [hN.ne',hD.ne']
    rw [hAlg]
    calc
      _ = (d/D)*(N^q/2) := by unfold c; ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hρd hD.le) hk
        (div_nonneg hNq.le (by norm_num)) (div_nonneg hρ.le hD.le)
  have hRigScale : a*N^(ξ-1) ≤ M*N^ξ := by
    unfold a
    have hPow : N*N^(ξ-1) = N^ξ := by
      calc
        _ = N^(1:ℝ)*N^(ξ-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN,show (1:ℝ)+(ξ-1)=ξ by ring]
    rw [mul_comm N ρ,mul_assoc,hPow]
    exact mul_le_mul_of_nonneg_right hρM (Real.rpow_nonneg hN.le _)
  have hGL := hScaledGap.trans (mul_le_mul_of_nonneg_left hLeft ha)
  have hGU := hScaledGap.trans (mul_le_mul_of_nonneg_left hRight ha)
  have hXR := (mul_le_mul_of_nonneg_left (abs_le.mp hRigL).2 ha).trans hRigScale
  have hXL := mul_le_mul_of_nonneg_left (abs_le.mp hRigU).1 ha
  rw [mul_neg] at hXL
  have hXL' := (neg_le_neg hRigScale).trans hXL
  obtain ⟨hCneg,hCpos⟩ := abs_le.mp hCenter
  change a*(xL-E) < -S-ε ∧ S+ε < a*(xU-E)
  change -C ≤ a*(γ₀-E) at hCneg
  change a*(γ₀-E) ≤ C at hCpos
  rw [show a*(xL-E) = a*(xL-γL)-a*(γ₀-γL)+a*(γ₀-E) by ring,
    show a*(xU-E) = a*(xU-γU)+a*(γU-γ₀)+a*(γ₀-E) by ring]
  exact ⟨by linarith only [hMargin,hGL,hXR,hCpos],
    by linarith only [hMargin,hGU,hXL',hCneg]⟩

/-- For exact symmetric endpoints the full finite band has cardinal
\(2k+1\), including both endpoints and the selected origin. -/
theorem card_lsy_padded_endpoint_rank_band {n k : ℕ} (lo hi center : Fin n)
    (hL : (lo:ℝ) = (center:ℝ)-(k:ℝ)) (hU : (hi:ℝ) = (center:ℝ)+(k:ℝ)) :
    (Finset.Icc lo hi).card = 2*k+1 := by
  have hk : k ≤ center.val := by
    exact_mod_cast (show (k:ℝ) ≤ (center:ℝ) by linarith only [hL,Nat.cast_nonneg (α := ℝ) lo.val])
  have hLo : lo.val = center.val-k := by
    exact_mod_cast (hL.trans (Nat.cast_sub hk).symm)
  have hHi : hi.val = center.val+k := by
    exact_mod_cast (hU.trans (Nat.cast_add center.val k).symm)
  rw [Fin.card_Icc,hLo,hHi]
  omega

end LevyProbe
