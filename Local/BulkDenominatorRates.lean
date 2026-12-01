module

public import Local.RemovalDenominatorComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Insert the manuscript scales into the single-site denominator comparisons. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace LevyProbe

private theorem eventually_log_dimension_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _

private theorem positive_height_and_power_cap {n : ℕ} (hn : 0 < n) {ϖ η q : ℝ}
    (hϖ : ϖ < 1/2) (hη : (n : ℝ)^(-ϖ) ≤ η) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    0 < η ∧ (n : ℝ)⁻¹ ≤ η ∧ η^(-q) ≤ (n : ℝ) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hη₀ : 0 < η := (Real.rpow_pos_of_pos hN _).trans_le hη
  have hη₁ : (n : ℝ)⁻¹ ≤ η := by
    have h := Real.rpow_le_rpow_of_exponent_le hN₁ (show (-1:ℝ) ≤ -ϖ by linarith)
    rw [Real.rpow_neg hN.le, Real.rpow_one] at h
    exact h.trans hη
  have hηpow :
      η^(-q) ≤ ((n : ℝ)^(-1:ℝ))^(-q) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN _)
      (by simpa [Real.rpow_neg hN.le] using hη₁) (neg_nonpos.mpr hq)
  rw [← Real.rpow_mul hN.le, show (-1:ℝ)*(-q) = q by ring] at hηpow
  refine ⟨hη₀,hη₁,hηpow.trans ?_⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁ hq₁

private theorem one_le_n_height_sq {n : ℕ} (hn : 0 < n) {ϖ η : ℝ}
    (hϖ : ϖ < 1/2) (hη : (n : ℝ)^(-ϖ) ≤ η) : 1 ≤ (n : ℝ)*η^2 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hPow : (n : ℝ)^(-1:ℝ) ≤ η^2 := by
    calc
      _ ≤ (n : ℝ)^((-ϖ)*2) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
      _ = ((n : ℝ)^(-ϖ))^2 := by
        rw [← Real.rpow_mul_natCast hN.le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hη _
  have h := mul_le_mul_of_nonneg_left hPow hN.le
  rwa [Real.rpow_neg hN.le, Real.rpow_one, mul_inv_cancel₀ hN.ne'] at h

private theorem logarithmic_denominator_exponents {L B : ℝ}
    (hL : 1 ≤ L) (hB : 0 < B) {q : ℝ} (hq₁ : q ≤ 1) :
    let ℓ := L^(-B)
    0 < ℓ ∧ 1 ≤ ℓ⁻¹ ∧ ℓ^(-q) ≤ L^(2*B) ∧ ℓ^(-q-1) ≤ L^(2*B) := by
  let ℓ := L^(-B)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hL₀ _
  have hℓle : ℓ ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (neg_nonpos.mpr hB.le)
  have hInv : 1 ≤ ℓ⁻¹ := (one_le_inv₀ hℓ).2 hℓle
  have hqCap : ℓ^(-q) ≤ L^(2*B) := by
    dsimp [ℓ]
    rw [← Real.rpow_mul hL₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    nlinarith only [mul_le_mul_of_nonneg_left hq₁ hB.le, hB]
  have hDerCap : ℓ^(-q-1) ≤ L^(2*B) := by
    dsimp [ℓ]
    rw [← Real.rpow_mul hL₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    nlinarith only [mul_le_mul_of_nonneg_left hq₁ hB.le]
  exact ⟨hℓ,hInv,hqCap,hDerCap⟩

private theorem heavyThreshold_eq {n : ℕ} (hn : 0 < n) {η C : ℝ} (hη : 0 < η) :
    C*((n : ℝ)*η^2)^(1/4:ℝ)/(Real.sqrt n*η) = C*((n : ℝ)*η^2)^(-(1/4):ℝ) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let a := (n : ℝ)*η^2
  have ha : 0 < a := mul_pos hN (sq_pos_of_pos hη)
  have hS : Real.sqrt n*η = Real.sqrt a := by
    dsimp [a]
    rw [Real.sqrt_mul hN.le, Real.sqrt_sq_eq_abs, abs_of_pos hη]
  change C*a^(1/4:ℝ)/(Real.sqrt n*η) = C*a^(-(1/4):ℝ)
  rw [hS, Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub ha]
  congr 2
  norm_num

/-- `diagonal`: inserting the exact Schur error tail yields the bulk
inverse-power mean error, uniformly over the full manuscript height window. -/
theorem eventually_removedDiagonalPower_mean_sub_le {α ϖ high : ℝ}
    (hα : α ∈ Ioo 1 2) (hϖ : ϖ < 1/2) (hHigh : 0 < high)
    (p : Cutoffs α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin n) (E η q : ℝ), (n : ℝ)^(-ϖ) ≤ η → η ≤ high →
      0 ≤ q → q ≤ 1 →
      let P := coupledUpperPairs law n
      let L := Real.log n
      let ℓ := L^(-30/(α-1))
      let G := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ
      P.real Gᶜ ≤ (n : ℝ)^(-10:ℝ) →
      ‖(∫ x, (-Complex.I * diagonalResolvent (removedFromPairs p.toRemovalCutoff x) i E η)^(q : ℂ) ∂P) -
        ∫ x, (removedDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) ∂P‖ ≤
        3 * L^(70/(α-1)) * ((n : ℝ)*η^2)^(-α/8) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα.1
  obtain ⟨C,hC,hHeavy⟩ :=
    measureReal_removed_singleSiteCavityError_heavy_tail ⟨hα₀,hα.2⟩ hHigh p law
  have hBl : 0 < 10/(α-1) := div_pos (by norm_num) (sub_pos.mpr hα.1)
  have hLogLarge : ∀ᶠ n : ℕ in atTop, 3*C ≤ (Real.log n)^(10/(α-1)) :=
    ((tendsto_rpow_atTop hBl).comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_log_dimension_ge_one, hLogLarge,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (high^2)] with n hn hL hLogLarge hHighN
  intro i E η q hηFloor hηTop hq hq₁ P L ℓ G hBad
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  obtain ⟨hη, hηn, hηCap⟩ := positive_height_and_power_cap hn hϖ hηFloor hq hq₁
  let B := 30/(α-1)
  have hB : 0 < B := div_pos (by norm_num) (sub_pos.mpr hα.1)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hℓeq : ℓ = L^(-B) := by dsimp [ℓ,B]; rw [neg_div]
  obtain ⟨hℓ, _, hCap, hDer⟩ := logarithmic_denominator_exponents hL hB hq₁
  have hℓ' : 0 < ℓ := hℓeq ▸ hℓ
  have hCap' : ℓ^(-q) ≤ L^(2*B) := hℓeq ▸ hCap
  have hDer' : ℓ^(-q-1) ≤ L^(2*B) := hℓeq ▸ hDer
  let a := (n : ℝ)*η^2
  have ha : 1 ≤ a := one_le_n_height_sq hn hϖ hηFloor
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  let t := a^(1/4:ℝ)
  let v := C*a^(-(1/4):ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow ha (by norm_num)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hTailPull :
      P.real {x | v ≤ ‖singleSiteCavityError (removedFromPairs p.toRemovalCutoff x) i E η‖} ≤ C*a^(-α/8) := by
    have hMap : MeasurePreserving (removedFromPairs p.toRemovalCutoff (n := n)) P (removedLaw p law n) :=
      ⟨measurable_removedFromPairs p.toRemovalCutoff n, map_coupledUpperPairs_removed p.toRemovalCutoff law n⟩
    have he := hHeavy n hn i E η t hη hηTop ht
    rw [show C*t/(Real.sqrt n*η) = v from heavyThreshold_eq hn hη] at he
    have hScale : t^(-α/2) = a^(-α/8) := by
      dsimp [t]
      rw [← Real.rpow_mul ha₀.le]
      congr 1
      ring
    have hr : Measurable fun y : UpperEntries n => singleSiteCavityError y i E η := by
      have hrow (j : {j : Fin n // j ≠ i}) :
          Measurable (fun y : UpperEntries n => (symmetricFill y i j)) :=
        measurable_pi_apply (rowUpperIndex i j)
      have hquad := measurable_offDiagonalQuadratic_comp
        (fun y : UpperEntries n => minorResolvent y i E η)
        (fun y j => symmetricFill y i j)
        (fun j k => measurable_minorResolvent_apply i j k E η hη.ne') hrow
      have hd : Measurable (fun y : UpperEntries n => (symmetricFill y i i : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (rowUpperIndex i i))
      exact hd.sub hquad
    have hSet : MeasurableSet {x : UpperEntries n | v ≤ ‖singleSiteCavityError x i E η‖} :=
      measurableSet_le measurable_const hr.norm
    change P.real (removedFromPairs p.toRemovalCutoff ⁻¹' {x : UpperEntries n |
      v ≤ ‖singleSiteCavityError x i E η‖}) ≤ _
    rw [← map_measureReal_apply hMap.measurable hSet, hMap.map_eq, ← hScale]
    exact he
  have hvCap : v ≤ C*a^(-α/8) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ha (by linarith [hα.2])) hC.le
  have hMainLog : (3*C)*L^(2*B) ≤ L^(70/(α-1)) := by
    calc
      _ ≤ L^(10/(α-1))*L^(2*B) := mul_le_mul_of_nonneg_right hLogLarge
        (Real.rpow_nonneg hL₀.le _)
      _ = _ := by rw [← Real.rpow_add hL₀]; congr 1; dsimp [B]; ring
  have haBound : a ≤ (n : ℝ)^2 := by
    have hηSq := pow_le_pow_left₀ hη.le hηTop 2
    have h := mul_le_mul_of_nonneg_left (hηSq.trans hHighN) hN.le
    exact h.trans_eq (by ring)
  have hRare : (n : ℝ) * (n : ℝ)^(-10:ℝ) ≤ a^(-α/8) := by
    calc
      _ = (n : ℝ)^(-9:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hN]
        norm_num
      _ ≤ (n : ℝ) ^ (-α/4) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith [hα.2])
      _ = ((n : ℝ)^2)^(-α/8) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hN.le]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ha₀ haBound (by linarith)
  have h := norm_removedDiagonalPower_mean_sub_le_of_good p law i E η ℓ q v
    hη hℓ' hq hv
  refine h.trans ?_
  have hlp : 1 ≤ L^(70/(α-1)) := Real.one_le_rpow hL
    (div_nonneg (by norm_num) (sub_nonneg.mpr hα.1.le))
  have hDerq : q*ℓ^(-q-1) ≤ L^(2*B) :=
    (mul_le_mul_of_nonneg_right hq₁ (Real.rpow_nonneg hℓ'.le _)).trans
      (by simpa only [one_mul] using hDer')
  have hSecond : 2*ℓ^(-q)*P.real {x | v ≤ ‖singleSiteCavityError (removedFromPairs p.toRemovalCutoff x) i E η‖} ≤
      2*L^(2*B)*(C*a^(-α/8)) := by
    have hP := mul_le_mul hCap' hTailPull measureReal_nonneg (Real.rpow_nonneg hL₀.le _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 2)
  have hThird : 2*η^(-q)*P.real Gᶜ ≤ 2*((n : ℝ)*(n : ℝ)^(-10:ℝ)) := by
    have hP := mul_le_mul hηCap hBad measureReal_nonneg hN.le
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ L^(2*B)*(C*a^(-α/8)) + 2*L^(2*B)*(C*a^(-α/8)) + 2*((n : ℝ)*(n : ℝ)^(-10:ℝ)) :=
      add_le_add (add_le_add (mul_le_mul hDerq hvCap hv (Real.rpow_nonneg hL₀.le _)) hSecond) hThird
    _ = (3*C)*L^(2*B)*a^(-α/8) + 2*((n : ℝ)*(n : ℝ)^(-10:ℝ)) := by ring
    _ ≤ L^(70/(α-1))*a^(-α/8) + 2*a^(-α/8) :=
      add_le_add (mul_le_mul_of_nonneg_right hMainLog (Real.rpow_nonneg ha₀.le _))
        (mul_le_mul_of_nonneg_left hRare (by norm_num))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hlp (Real.rpow_nonneg ha₀.le (-α/8))]

/-- `replacedenom`: insert the genuine stable substitution tail and the
bulk denominator floor. The bound uses the manuscript's exact stated rates. -/
theorem eventually_removedStableDiagonalPower_diff_le {α ϖ : ℝ}
    (hα : α ∈ Ioo 1 2) (hϖ : ϖ < 1/2) (p : Cutoffs α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin n) (E η q : ℝ),
      (n : ℝ)^(-ϖ) ≤ η → 0 ≤ q → q ≤ 1 →
      let P := coupledUpperPairs law n
      let L := Real.log n
      let ℓ := L^(-30/(α-1))
      let G := cavityDenominatorLevelGood p.toRemovalCutoff (n := n) 0 E η ℓ
      P.real Gᶜ ≤ (n : ℝ)^(-10:ℝ) →
      (∫ x, ‖(removedDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ) -
        (stableDiagonalDenominator p x i E η)^(-(q : ℝ) : ℂ)‖ ∂P) ≤
        9 * L^(100/(α-1)) * (n : ℝ)^(-2*removalComparisonExponent p.toRemovalCutoff) := by
  have hα' : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans hα.1,hα.2⟩
  obtain ⟨n₀,hStable⟩ := measureReal_removed_stable_cavity_difference_lt hα' p law
  let B := 30/(α-1)
  let θ := removalComparisonExponent p.toRemovalCutoff
  have hB : 0 < B := div_pos (by norm_num) (sub_pos.mpr hα.1)
  have hθ : 0 < θ := removalComparisonExponent_pos hα' p
  have hθcap : 10*θ ≤ α/4 := (removalComparisonExponent_bounds p.toRemovalCutoff).2.2
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop (0:ℕ),
    eventually_log_dimension_ge_one] with n hn₀ hn hL
  intro i E η q hηFloor hq hq₁ P L ℓ G hBad
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  obtain ⟨hη,hηn,hηCap⟩ := positive_height_and_power_cap hn hϖ hηFloor hq hq₁
  have hηInv : η⁻¹ ≤ (n : ℝ) := by
    simpa only [Real.rpow_neg_one] using
      (positive_height_and_power_cap hn hϖ hηFloor (q := 1) zero_le_one le_rfl).2.2
  have hℓeq : ℓ = L^(-B) := by dsimp [ℓ,B]; rw [neg_div]
  obtain ⟨hℓ, hInv, _, hDer⟩ := logarithmic_denominator_exponents hL hB hq₁
  have hℓ' : 0 < ℓ := hℓeq ▸ hℓ
  have hInv' : 1 ≤ ℓ⁻¹ := hℓeq ▸ hInv
  have hDer' : ℓ^(-q-1) ≤ L^(2*B) := hℓeq ▸ hDer
  have hLow : 1 ≤ L^(2*B) := Real.one_le_rpow hL (by positivity)
  have hLog : L^(2*B) ≤ L^(100/(α-1)) := by
    apply Real.rpow_le_rpow_of_exponent_le hL
    dsimp [B]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hα.1.le)
    norm_num
  let v := (n : ℝ)^(-4*θ)
  let w := (n : ℝ)^(-2*θ)
  have hv : 0 ≤ v := Real.rpow_nonneg hN.le _
  have hw : 0 ≤ w := Real.rpow_nonneg hN.le _
  have hvw : v ≤ w := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hθ])
  have hR : (n : ℝ)*(n : ℝ)^(-10:ℝ) = (n : ℝ)^(-9:ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hN]
    norm_num
  have hR1 : (n : ℝ)^(-9:ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN₁
      (by norm_num : (-9:ℝ) ≤ 0)
  have hRv : (n : ℝ)^(-9:ℝ) ≤ w :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hθcap,hα.2])
  let roundoff := P.real Gᶜ
  have hRoff : 0 ≤ roundoff := measureReal_nonneg
  have hInvBad : η⁻¹ * roundoff ≤ 1 := by
    refine (mul_le_mul hηInv hBad hRoff hN.le).trans ?_
    exact hR.trans_le hR1
  let M := ∫ x, ‖diagonalResolvent x i E η‖ ∂(removedLaw p law n)
  have hM : M ≤ ℓ⁻¹ + 1 :=
    (integral_norm_removedDiagonalResolvent_le_of_good p law i E η ℓ hη hℓ').trans
      (add_le_add le_rfl hInvBad)
  have hM' : 1 + M ≤ 3*ℓ⁻¹ := by linarith only [hM,hInv']
  let badRow := {x : UpperIndex n → ℝ × ℝ | v ≤
    ‖diagonalCavitySum (removedFromPairs p.toRemovalCutoff x) i E η - stableDiagonalCavitySum p.toRemovalCutoff x i E η‖}
  have hT : P.real badRow ≤ 3*v*ℓ⁻¹ := by
    have hs := (hStable n hn₀ hn i i E η hηn).le
    exact hs.trans ((mul_le_mul_of_nonneg_left hM' hv).trans_eq (by ring))
  have hProd : ℓ^(-q)*ℓ⁻¹ = ℓ^(-q-1) := by
    rw [← Real.rpow_neg_one ℓ, ← Real.rpow_add hℓ']
    congr 1
  have hDerq : q*ℓ^(-q-1) ≤ L^(2*B) :=
    (mul_le_mul_of_nonneg_right hq₁ (Real.rpow_nonneg hℓ'.le _)).trans
      (by simpa only [one_mul] using hDer')
  have hTerm2 : 2*ℓ^(-q)*P.real badRow ≤ 6*L^(2*B)*v := by
    calc
      _ ≤ 2*ℓ^(-q)*(3*v*ℓ⁻¹) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 6*(ℓ^(-q)*ℓ⁻¹)*v := by ring
      _ ≤ _ := by rw [hProd]; gcongr
  have hTerm3 : 2*η^(-q)*roundoff ≤ 2*w := by
    calc
      _ ≤ 2*((n : ℝ)*(n : ℝ)^(-10:ℝ)) := by
        have hP := mul_le_mul hηCap hBad hRoff hN.le
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 2)
      _ ≤ _ := by rw [hR]; exact mul_le_mul_of_nonneg_left hRv (by norm_num)
  have h := integral_removedStableDiagonalPower_diff_le_of_good p law i E η ℓ q v
    hη hℓ' hq hv
  refine h.trans ?_
  calc
    _ ≤ L^(2*B)*v + 6*L^(2*B)*v + 2*w :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hDerq hv) hTerm2) hTerm3
    _ = 7*L^(2*B)*v + 2*w := by ring
    _ ≤ 9*L^(2*B)*w := by
      have hA := mul_le_mul_of_nonneg_left hvw (by positivity : 0 ≤ 7*L^(2*B))
      have hB' := mul_le_mul_of_nonneg_right hLow hw
      nlinarith only [hA,hB']
    _ ≤ _ := by gcongr

end LevyProbe
