module

public import Gaussian.ShortRangeComparisonIntegratedEnergyScale
public import Gaussian.ShortRangeComparisonExteriorClockLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual dissipation scale with its polynomial growth accounted for. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The common normalized energy budget follows from the exact
initial, drift and martingale powers, as used in the original
zero-core-force comparison. -/
theorem shortRangeComparison_native_energy_scale
    {N s₀ first last clock clockFloor width driftConstant mean exterior noise growth
        Kw Kc Km Ke Kn : ℝ}
    (hN : 1 ≤ N) (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ 1) (hFirst : 0 < first)
    (hFirst₁ : first ≤ 1) (hTime : last-first ≤ 1) (hClock : 0 < clockFloor)
    (hClockLo : clockFloor ≤ clock) (hWidth₀ : 0 ≤ width) (hC₀ : 0 ≤ driftConstant)
    (hExterior₀ : 0 ≤ exterior) (hG : 1 ≤ growth)
    (hKw : 0 ≤ Kw) (hKc : 0 ≤ Kc) (hKm : 0 ≤ Km) (hKe : 0 ≤ Ke) (hKn : 0 ≤ Kn)
    (hWidth : width ≤ Kw*growth/N) (hC : driftConstant ≤ Kc*growth^6)
    (hMean : mean ≤ (Km*growth^6/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first)+Ke/N)
    (hExterior : exterior ≤ Ke/N) (hNoise : noise ≤ (Kn*growth^5)/(first*Real.sqrt (N*s₀))) :
    let Kd := 2*Kc*(Real.sqrt (Kw/clockFloor)/clockFloor)
    let K := Km+Ke+Kd+Kn
    let drift := (2*(driftConstant*(Real.sqrt (width/clock)/clock))*s₀^(-(1/2):ℝ))/first
    (2*mean+drift+(last-first)*exterior+noise)/(4/5:ℝ) ≤
      (7*K*growth^7/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first) := by
  intro Kd K drift
  have hN₀ := zero_lt_one.trans_le hN
  have hClock₀ := hClock.trans_le hClockLo
  have hG₀ := zero_le_one.trans hG
  have hKdiff : 0 ≤ Kd := by unfold Kd; positivity
  have hK₀ : 0 ≤ K := by unfold K; positivity
  have hG₇ : 1 ≤ growth^7 := one_le_pow₀ hG
  have hG₆ : growth^6 ≤ growth^7 := by
    simpa only [pow_succ] using le_mul_of_one_le_right (show 0 ≤ growth^6 by positivity) hG
  have hG₅ : growth^5 ≤ growth^7 := hG₆.trans' (by
    simpa only [pow_succ] using le_mul_of_one_le_right (show 0 ≤ growth^5 by positivity) hG)
  have hGRoot : Real.sqrt growth ≤ growth := by
    simpa only [Real.sqrt_sq hG₀] using Real.sqrt_le_sqrt
      (show growth ≤ growth^2 by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG)
  let R := Real.sqrt (N*s₀)
  have hR : 0 < R := Real.sqrt_pos_of_pos (mul_pos hN₀ h₀)
  have hReciprocal : N⁻¹ ≤ (first*R)⁻¹ :=
    shortRangeComparison_inverse_count_le_energy_clock hN h₀ h₀₁ hFirst hFirst₁
  have hMeanSmall : Ke/N ≤ (Ke/first)*(R⁻¹+s₀/first) := by
    calc
      _ = Ke*N⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ Ke*(first*R)⁻¹ := mul_le_mul_of_nonneg_left hReciprocal hKe
      _ = (Ke/first)*R⁻¹ := by simp only [div_eq_mul_inv,mul_inv,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hMean' : mean ≤ (K*growth^7/first)*(R⁻¹+s₀/first) := by
    have hCoeff : Km*growth^6+Ke ≤ K*growth^7 := by
      have hA := mul_le_mul_of_nonneg_left hG₆ hKm
      have hB := le_mul_of_one_le_right hKe hG₇
      have hC : Km+Ke ≤ K := by unfold K; linarith only [hKdiff,hKn]
      calc
        _ ≤ Km*growth^7+Ke*growth^7 := add_le_add hA hB
        _ = (Km+Ke)*growth^7 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
    calc
      _ ≤ (Km*growth^6/first)*(R⁻¹+s₀/first)+Ke/N := hMean
      _ ≤ (Km*growth^6/first)*(R⁻¹+s₀/first)+(Ke/first)*(R⁻¹+s₀/first) :=
        add_le_add le_rfl hMeanSmall
      _ = ((Km*growth^6+Ke)/first)*(R⁻¹+s₀/first) := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCoeff hFirst.le) (by positivity)
  have hRpow : s₀^(-(1/2):ℝ) = (Real.sqrt s₀)⁻¹ := by rw [Real.rpow_neg h₀.le,Real.sqrt_eq_rpow]
  have hDrift : drift ≤ (K*growth^7)/(first*R) := by
    have hBound := shortRangeComparison_integrated_drift_coefficient_le hN₀ h₀ hFirst hClock₀ hClock
      hClockLo hWidth₀ hWidth (show 0 ≤ Kw*growth by positivity) hC₀ hC
    unfold drift
    rw [hRpow]
    refine hBound.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show Kw*growth/clockFloor = (Kw/clockFloor)*growth by ring,
      Real.sqrt_mul (by positivity : 0 ≤ Kw/clockFloor)]
    have hCoeff :
        2*(Kc*growth^6)*(Real.sqrt (Kw/clockFloor)*Real.sqrt growth/clockFloor) =
          Kd*(growth^6*Real.sqrt growth) := by unfold Kd; ring
    rw [hCoeff]
    calc
      _ ≤ Kd*(growth^6*growth) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGRoot (by positivity)) hKdiff
      _ ≤ K*growth^7 := by
        rw [← pow_succ]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold K
        linarith only [hKm,hKe,hKn]
  have hExterior' : (last-first)*exterior ≤ (K*growth^7)/(first*R) := by
    calc
      _ ≤ exterior := mul_le_of_le_one_left hExterior₀ hTime
      _ ≤ Ke/N := hExterior
      _ ≤ Ke/(first*R) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hReciprocal hKe
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (show Ke ≤ K by unfold K; linarith only [hKm,hKdiff,hKn]).trans
          (le_mul_of_one_le_right hK₀ hG₇)
  have hNoise' : noise ≤ (K*growth^7)/(first*R) := by
    refine hNoise.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul (show Kn ≤ K by unfold K; linarith only [hKm,hKe,hKdiff]) hG₅ (by positivity) hK₀
  simpa only [mul_assoc] using shortRangeComparison_actual_dissipation_scale hN₀ h₀ hFirst (by positivity)
    hMean' hDrift hExterior' hNoise'

end LevyProbe
