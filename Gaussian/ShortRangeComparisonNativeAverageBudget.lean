module

public import Gaussian.ShortRangeComparisonNativeEnergyScale
public import Gaussian.ShortRangeComparisonSobolevScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One uniform coefficient for the native squared comparison average. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The energy, local Sobolev, block mass and profile errors have
one common coefficient of order `growth^9`. The start-dependent
profile has already been bounded over the whole auxiliary window. -/
theorem shortRangeComparison_native_average_coefficients
    {N s₀ first t₁ clock clockFloor width driftConstant mean exterior noise growth
      Kw Kc Km Ke Kn Ks Kmass Kprofile sobolev mass approximation : ℝ}
    (hN : 1 ≤ N) (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ 1) (hFirst : 0 < first)
    (hFirst₁ : first ≤ 1) (ht₁ : 0 < t₁) (hTime : 2*t₁-first ≤ 1) (hClock : 0 < clockFloor)
    (hClockLo : clockFloor ≤ clock) (hWidth₀ : 0 ≤ width) (hC₀ : 0 ≤ driftConstant)
    (hExterior₀ : 0 ≤ exterior) (hG : 1 ≤ growth)
    (hKw : 0 ≤ Kw) (hKc : 0 ≤ Kc) (hKm : 0 ≤ Km) (hKe : 0 ≤ Ke) (hKn : 0 ≤ Kn)
    (hKs : 0 ≤ Ks) (hKmass : 0 ≤ Kmass) (hKprofile : 0 ≤ Kprofile)
    (hWidth : width ≤ Kw*growth/N) (hC : driftConstant ≤ Kc*growth^6)
    (hMean : mean ≤ (Km*growth^6/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first)+Ke/N)
    (hExterior : exterior ≤ Ke/N) (hNoise : noise ≤ (Kn*growth^5)/(first*Real.sqrt (N*s₀)))
    {ell : ℝ} (hEll : 0 < ell)
    (hSob : sobolev ≤ Ks*growth^4/N^2)
    (hMass : mass ≤ Kmass*growth*((N*t₁)/ell+(N*t₁)⁻¹))
    (hProfile : approximation ≤ Kprofile*growth^9*((2*first)/t₁)/(N*t₁)) :
    let Kd := 2*Kc*(Real.sqrt (Kw/clockFloor)/clockFloor)
    let K₀ := 1+7*(Km+Ke+Kd+Kn)+Ks+Kmass+2*Kprofile
    let K := K₀*growth^9
    let dissipation :=
      (2*mean+(2*(driftConstant*(Real.sqrt (width/clock)/clock))*s₀^(-(1/2):ℝ))/first+
        (2*t₁-first)*exterior+noise)/(4/5:ℝ)
    1 ≤ K₀ ∧ 0 ≤ K ∧ sobolev ≤ K/N^2 ∧
      dissipation ≤ (K/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first) ∧
      mass ≤ K*((N*t₁)/ell+(N*t₁)⁻¹) ∧ approximation ≤ K*(first/t₁)/(N*t₁) := by
  intro Kd K₀ K dissipation
  have hG₀ : 0 ≤ growth := zero_le_one.trans hG
  have hN₀ := zero_lt_one.trans_le hN
  have hKd : 0 ≤ Kd := by unfold Kd; positivity
  have hEnergyCoeff : 7*(Km+Ke+Kd+Kn) ≤ K₀ := by unfold K₀; linarith only [hKs,hKmass,hKprofile]
  have h₁ : 1 ≤ K₀ := by unfold K₀; linarith only [hKm,hKe,hKd,hKn,hKs,hKmass,hKprofile]
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans h₁) (pow_nonneg hG₀ _)
  have hPow {k : ℕ} (hk : k ≤ 9) : growth^k ≤ growth^9 := pow_le_pow_right₀ hG hk
  have hS : Ks*growth^4 ≤ K := by
    refine (mul_le_mul_of_nonneg_left (hPow (by norm_num)) hKs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : 0 ≤ 7*(Km+Ke+Kd+Kn) := by positivity
    unfold K₀
    linarith only [hh,hKmass,hKprofile]
  have hMassK : Kmass*growth ≤ K := by
    have hh : growth ≤ growth^9 := by simpa only [pow_one] using hPow (k := 1) (by norm_num)
    refine (mul_le_mul_of_nonneg_left hh hKmass).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : 0 ≤ 7*(Km+Ke+Kd+Kn) := by positivity
    unfold K₀
    linarith only [hh,hKs,hKprofile]
  have hProfileK : (2*Kprofile)*growth^9 ≤ K := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh : 0 ≤ 7*(Km+Ke+Kd+Kn) := by positivity
    unfold K₀
    linarith only [hh,hKs,hKmass]
  have hD : (7*(Km+Ke+Kd+Kn))*growth^7 ≤ K :=
    mul_le_mul hEnergyCoeff (hPow (by norm_num)) (by positivity) (zero_le_one.trans h₁)
  have hEnergy := shortRangeComparison_native_energy_scale hN h₀ h₀₁ hFirst hFirst₁ hTime hClock hClockLo
    hWidth₀ hC₀ hExterior₀ hG hKw hKc hKm hKe hKn hWidth hC hMean hExterior hNoise
  refine ⟨h₁,hK,hSob.trans (div_le_div_of_nonneg_right hS (by positivity)),?_,?_,?_⟩
  · refine hEnergy.trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hFirst.le) (by positivity)
  · exact hMass.trans (mul_le_mul_of_nonneg_right hMassK (by positivity))
  · refine hProfile.trans ?_
    have hRewrite : Kprofile*growth^9*((2*first)/t₁)/(N*t₁) =
        ((2*Kprofile)*growth^9)*(first/t₁)/(N*t₁) := by
      simp only [div_eq_mul_inv]
      ring
    rw [hRewrite]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hProfileK (by positivity)) (by positivity)

end LevyProbe
