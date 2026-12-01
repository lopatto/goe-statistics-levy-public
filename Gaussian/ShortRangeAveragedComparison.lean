module

public import Gaussian.ShortRangeIntegratedEnergy
public import Gaussian.ShortRangeBlockMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Synthesis of the weighted energy and local mass estimates for homogenization. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: a dissipative Itô identity, a local
mass estimate, and the continuum profile replacements imply the
quadratically averaged entry comparison. This connects the finite
energy method of LSY v4 (3.158) to the averaged kernel estimate (3.160). -/
theorem integral_shortRangeProfileComparison_sq_le {n : ℕ} {start a b : ℝ}
    (hStart : start ≤ a) (hab : a < b) (center : Fin n) (radius : ℕ)
    (hLeft : radius ≤ center.val) (hRight : center.val + radius < n)
    (rate : ℝ → Fin n → Fin n → ℝ) (w f : ℝ → Fin n → ℝ)
    (profile drift error : ℝ → ℝ) {σ c dissipation massError approximation noise noiseBound : ℝ}
    (hc : 0 < c) (hDissipate : 0 < dissipation) (hMassError : 0 ≤ massError) (hApprox : 0 ≤ approximation)
    (hRate : ∀ t ∈ Icc start b, ∀ i j, 0 ≤ rate t i j)
    (hLower : ∀ t ∈ Icc a b, ∀ i ∈ shortRangeIndexBlock center radius,
      ∀ j ∈ shortRangeIndexBlock center radius, i ≠ j → c * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤ rate t i j)
    (hMass : ∀ t ∈ Icc a b, |(∑ i ∈ shortRangeIndexBlock center radius, w t i) -
      (∑ i ∈ shortRangeIndexBlock center radius, f t i)| ≤ massError)
    (hProfile : ∀ t ∈ Icc a b, |σ * f t center - profile t| ≤ approximation)
    (hProfileInt : IntervalIntegrable (fun t => (σ * w t center - profile t)^2) volume a b)
    (hEnergyInt : IntervalIntegrable (fun t => shortRangeDirichletEnergy (rate t) (w t - f t)) volume start b)
    (hDriftInt : IntervalIntegrable drift volume start b) (hErrorInt : IntervalIntegrable error volume start b)
    (hDrift : ∀ t ∈ Icc start b,
      drift t ≤ -dissipation * shortRangeDirichletEnergy (rate t) (w t - f t) + error t)
    (hIto : (∑ i, (w b i - f b i)^2) - (∑ i, (w start i - f start i)^2) =
      (∫ t in start..b, drift t) + noise)
    (hNoise : |noise| ≤ noiseBound) :
    let sobolev := 2 * ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (4 / c)
    let initial := ∑ i, (w start i - f start i)^2
    let energyBound := (initial + (∫ t in start..b, error t) + noiseBound) / dissipation
    (∫ t in a..b, (σ * w t center - profile t)^2) / (b - a) ≤
      (2 * σ^2 * sobolev) * energyBound / (b - a) +
        (4 * σ^2 * (massError / (2 * (radius : ℝ) + 1))^2 + 2 * approximation^2) := by
  let E (t : ℝ) := shortRangeDirichletEnergy (rate t) (w t - f t)
  let sobolev := 2 * ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (4 / c)
  let initial := ∑ i, (w start i - f start i)^2
  let energyBound := (initial + (∫ t in start..b, error t) + noiseBound) / dissipation
  have hSb : start ≤ b := hStart.trans hab.le
  have hWhole := integral_shortRangeEnergy_le_of_ito_drift hSb hDissipate
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hEnergyInt hErrorInt hDriftInt hDrift hIto hNoise
  have hLocalInt : IntervalIntegrable E volume a b := hEnergyInt.mono (by
    rw [uIcc_of_le hab.le, uIcc_of_le hSb]
    exact Icc_subset_Icc_left hStart) le_rfl
  have hEnergy (t : ℝ) (ht : t ∈ Icc start b) : 0 ≤ E t :=
    shortRangeDirichletEnergy_nonneg (hRate t ht) _
  have hLocal : (∫ t in a..b, E t) ≤ energyBound :=
    (intervalIntegral.integral_mono_interval hStart hab.le le_rfl
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hEnergy t (Ioc_subset_Icc_self ht)) hEnergyInt).trans hWhole
  have hPoint (t : ℝ) (ht : t ∈ Icc a b) : (σ * w t center - profile t)^2 ≤
      (2 * σ^2 * sobolev) * E t +
        (4 * σ^2 * (massError / (2 * (radius : ℝ) + 1))^2 + 2 * approximation^2) := by
    let v := w t center - f t center
    let p := σ * f t center - profile t
    have hV := sq_shortRange_wf_sub_le_energy_add_mass (rate t) (w t) (f t) center radius hLeft hRight hc
      hMassError (hRate t (Icc_subset_Icc_left hStart ht)) (hLower t ht) (hMass t ht)
    have hP : p^2 ≤ approximation^2 := by
      rw [← sq_abs p]
      exact (sq_le_sq₀ (abs_nonneg _) hApprox).mpr (hProfile t ht)
    have hSum : (σ * w t center - profile t)^2 ≤ 2 * σ^2 * v^2 + 2 * p^2 := by
      rw [show σ * w t center - profile t = σ * v + p by dsimp [v, p]; ring]
      nlinarith only [sq_nonneg (σ * v - p)]
    have hE := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 * σ^2)
    exact hSum.trans ((add_le_add hE (mul_le_mul_of_nonneg_left hP (by positivity))).trans_eq (by
      change 2 * σ^2 * (sobolev * E t + 2 * (massError / (2 * (radius : ℝ) + 1))^2) +
        2 * approximation^2 = _
      ring))
  have hScale : 0 ≤ 2 * σ^2 * sobolev := by dsimp [sobolev]; positivity
  exact integral_shortRangeAveragedErrorSq_le hab hScale hProfileInt hLocalInt hPoint hLocal

end LevyProbe
