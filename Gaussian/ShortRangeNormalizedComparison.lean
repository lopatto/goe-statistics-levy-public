module

public import Gaussian.ShortRangeAveragedComparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted kernel comparison in counting measure normalized by particle number. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the normalized Itô identity works
with the unnormalized discrete Sobolev estimate. The dissipation
contribution has one counting factor after converting back to a
kernel entry, while the local mass error has two. -/
theorem integral_shortRangeProfileComparison_sq_le_of_normalized_energy {n : ℕ} {start a b : ℝ}
    (hStart : start ≤ a) (hab : a < b) (center : Fin n) (radius : ℕ)
    (hLeft : radius ≤ center.val) (hRight : center.val + radius < n)
    (rate : ℝ → Fin n → Fin n → ℝ) (w f : ℝ → Fin n → ℝ)
    (profile drift error : ℝ → ℝ) {σ c dissipation massError approximation noise noiseBound : ℝ}
    (hScale : 0 < σ) (hc : 0 < c) (hDissipate : 0 < dissipation)
    (hMassError : 0 ≤ massError) (hApprox : 0 ≤ approximation)
    (hRate : ∀ t ∈ Icc start b, ∀ i j, 0 ≤ rate t i j)
    (hLower : ∀ t ∈ Icc a b, ∀ i ∈ shortRangeIndexBlock center radius,
      ∀ j ∈ shortRangeIndexBlock center radius,
        i ≠ j → c * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤ rate t i j)
    (hMass : ∀ t ∈ Icc a b, |(∑ i ∈ shortRangeIndexBlock center radius, w t i) -
      (∑ i ∈ shortRangeIndexBlock center radius, f t i)| ≤ massError)
    (hProfile : ∀ t ∈ Icc a b, |σ * f t center - profile t| ≤ approximation)
    (hProfileInt : IntervalIntegrable (fun t => (σ * w t center - profile t)^2) volume a b)
    (hEnergyInt : IntervalIntegrable (fun t => shortRangeDirichletEnergy (rate t) (w t - f t)) volume start b)
    (hDriftInt : IntervalIntegrable drift volume start b) (hErrorInt : IntervalIntegrable error volume start b)
    (hDrift : ∀ t ∈ Icc start b,
      drift t ≤ -dissipation * (σ * shortRangeDirichletEnergy (rate t) (w t - f t)) + error t)
    (hIto : σ * (∑ i, (w b i - f b i)^2) - σ * (∑ i, (w start i - f start i)^2) =
      (∫ t in start..b, drift t) + noise)
    (hNoise : |noise| ≤ noiseBound) :
    let sobolev := 2 * ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (4 / c)
    let initial := σ * (∑ i, (w start i - f start i)^2)
    let energyBound := (initial + (∫ t in start..b, error t) + noiseBound) / dissipation
    (∫ t in a..b, (σ * w t center - profile t)^2) / (b - a) ≤
      (2 * σ * sobolev) * energyBound / (b - a) +
        (4 * σ^2 * (massError / (2 * (radius : ℝ) + 1))^2 + 2 * approximation^2) := by
  have hDrift' (t : ℝ) (ht : t ∈ Icc start b) :
      drift t / σ ≤ -dissipation * shortRangeDirichletEnergy (rate t) (w t - f t) + error t / σ := by
    apply (div_le_iff₀ hScale).mpr
    convert hDrift t ht using 1
    rw [add_mul, div_mul_cancel₀ _ hScale.ne']
    ring
  have hIto' : (∑ i, (w b i - f b i)^2) - (∑ i, (w start i - f start i)^2) =
      (∫ t in start..b, drift t / σ) + noise / σ := by
    rw [intervalIntegral.integral_div, ← add_div, ← hIto, ← mul_sub, mul_div_cancel_left₀ _ hScale.ne']
  have hNoise' : |noise / σ| ≤ noiseBound / σ := by
    rw [abs_div, abs_of_pos hScale]
    exact div_le_div_of_nonneg_right hNoise hScale.le
  have h := integral_shortRangeProfileComparison_sq_le hStart hab center radius hLeft hRight
    rate w f profile (fun t => drift t / σ) (fun t => error t / σ) hc hDissipate hMassError hApprox hRate
    hLower hMass hProfile hProfileInt hEnergyInt (hDriftInt.div_const σ) (hErrorInt.div_const σ) hDrift' hIto' hNoise'
  dsimp only at h ⊢
  simp only [intervalIntegral.integral_div] at h
  convert h using 1
  field_simp [hScale.ne']

end LevyProbe
