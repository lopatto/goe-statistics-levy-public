module

public import Gaussian.ShortRangeComparisonEnergyTail
public import Gaussian.ShortRangeComparisonPaths
public import Gaussian.ShortRangeComparisonScales
public import Gaussian.ShortRangeIntegratedEnergy
public import Gaussian.ShortRangeTimeEnvelopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact integration of the signed drift and the comparison-energy remainder. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the signed drift and the quantitative
two-time remainder give the integrated normalized dissipation of LSY
v4 (3.158), with the force logarithm and exterior contribution explicit. -/
theorem integral_shortRangeComparisonEnergy_le_of_signedDrift
    {Ω ι : Type*} [Fintype ι] (p : ShortRangeComparisonPaths Ω ι)
    (rate : ℝ → ι → ι → ℝ) (ω : Ω)
    {scale σ s₀ s₁ b clock width C F exterior noiseBound : ℝ}
    (hScale : 0 ≤ scale) (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hb : s₁ ≤ b) (hClock : 0 < clock)
    (hWidth : 0 ≤ width) (hC : 0 ≤ C) (hF : 0 ≤ F) :
    let energy (t : ℝ) := scale * shortRangeDirichletEnergy (rate t) (p.diff t ω)
    let age (t : ℝ) := t - s₁ + s₀
    let initial := scale * (∑ i, (p.diff s₁ ω i)^2)
    let A := C * (Real.sqrt (width / clock) / clock)
    let B := F / clock
    IntervalIntegrable energy volume s₁ b →
    IntervalIntegrable (fun t => p.drift scale σ t ω) volume s₁ b →
    (∀ t ∈ Icc s₁ b,
      |p.drift scale σ t ω + energy t| ≤ (1/5 : ℝ) * energy t +
        (C * Real.sqrt (width / (clock * age t)) + F) * ((t + s₁)⁻¹ / (clock * age t)) + exterior) →
    |shortRangeComparisonEnergyRemainder scale s₁ p.diff (p.drift scale σ) ω b| ≤ noiseBound →
    (∫ t in s₁..b, energy t) ≤
      (initial + (2 * A * s₀^(-(1/2) : ℝ) + B * Real.log ((b - s₁ + s₀) / s₀)) / s₁ +
        (b - s₁) * exterior + noiseBound) / (4/5 : ℝ) := by
  intro energy age initial A B hEnergy hDrift hSigned hNoise
  let f (t : ℝ) := (A * age t^(-(3/2) : ℝ) + B * (age t)⁻¹) / (t + s₁)
  let final := scale * (∑ i, (p.diff b ω i)^2)
  let R := shortRangeComparisonEnergyRemainder scale s₁ p.diff (p.drift scale σ) ω b
  have hAge (t : ℝ) (ht : t ∈ Icc s₁ b) : 0 < age t := by dsimp only [age]; linarith only [ht.1,h₀]
  have hShift : Continuous age := (continuous_id.sub continuous_const).add continuous_const
  have hfCont : ContinuousOn f (Icc s₁ b) := by
    apply ((continuousOn_const.mul (hShift.continuousOn.rpow_const fun t ht => Or.inl (hAge t ht).ne')).add
      (continuousOn_const.mul (hShift.continuousOn.inv₀ fun t ht => (hAge t ht).ne'))).div
      (continuous_id.add continuous_const).continuousOn
    intro t ht
    exact (show 0 < t + s₁ by linarith only [ht.1,h₁]).ne'
  have hfInt : IntervalIntegrable f volume s₁ b := hfCont.intervalIntegrable_of_Icc hb
  have hfBound := integral_shortRangeComparisonEnvelope_le h₀ h₁ hb
    (show 0 ≤ A by unfold A; positivity) (show 0 ≤ B by unfold B; positivity)
  have hCext : IntervalIntegrable (fun _ : ℝ => exterior) volume s₁ b := continuous_const.intervalIntegrable _ _
  have hEq (t : ℝ) (ht : t ∈ Icc s₁ b) :
      (C * Real.sqrt (width / (clock * age t)) + F) * ((t + s₁)⁻¹ / (clock * age t)) = f t := by
    have h1 := shortRangeComparisonEnvelope_rescale (time := t) (start := s₁) (force := 0) hClock hWidth (hAge t ht)
    have h2 := shortRangeComparisonEnvelope_rescale (time := t) (start := s₁) (force := F) hClock
      (show 0 ≤ (0:ℝ) by norm_num) (hAge t ht)
    simp only [zero_div,add_zero,zero_mul] at h1
    simp only [zero_div,Real.sqrt_zero,zero_add,zero_mul] at h2
    calc
      _ = C * (Real.sqrt (width / (clock * age t)) / ((t + s₁) * clock * age t)) +
          F / ((t + s₁) * clock * age t) := by simp only [div_eq_mul_inv,mul_inv]; ring
      _ = f t := by rw [h1,h2]; unfold f A B; simp only [div_eq_mul_inv]; ring
  have hIneq (t : ℝ) (ht : t ∈ Icc s₁ b) :
      p.drift scale σ t ω ≤ -(4/5 : ℝ) * energy t + (f t + exterior) := by
    have h := (le_abs_self _).trans (hSigned t ht)
    rw [hEq t ht] at h
    linarith only [h]
  have hIdentity : final - initial = (∫ t in s₁..b, p.drift scale σ t ω) + R := by
    unfold final initial R shortRangeComparisonEnergyRemainder
    ring
  have h := integral_shortRangeEnergy_le_of_ito_drift hb (by norm_num : 0 < (4/5 : ℝ))
    (show 0 ≤ final from mul_nonneg hScale (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    hEnergy (hfInt.add hCext) hDrift hIneq hIdentity hNoise
  rw [intervalIntegral.integral_add hfInt hCext, intervalIntegral.integral_const, smul_eq_mul] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  change (∫ t in s₁..b, f t) ≤ _ at hfBound
  linarith only [hfBound]

end LevyProbe
