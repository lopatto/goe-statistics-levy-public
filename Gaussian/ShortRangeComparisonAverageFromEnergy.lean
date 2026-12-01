module

public import Gaussian.ShortRangeBlockMass
public import Gaussian.ShortRangeIntegratedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The averaged observed kernel entry from a normalized dissipation bound.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the normalized dissipation on the
observation interval, a normalized block mass difference, and a
pointwise profile replacement give the squared kernel time average.
The block term has the same counting normalization as (3.169). -/
theorem integral_shortRangeProfileComparison_sq_le_of_integrated_energy {n : ℕ} {a b : ℝ}
    (hab : a < b) (center : Fin n) (radius : ℕ) (hLeft : radius ≤ center.val) (hRight : center.val + radius < n)
    (rate : ℝ → Fin n → Fin n → ℝ) (w f : ℝ → Fin n → ℝ) (profile : ℝ → ℝ)
    {scale c massError approximation energyBound : ℝ}
    (hScale : 0 < scale) (hc : 0 < c) (hMassError : 0 ≤ massError) (hApprox : 0 ≤ approximation)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    (hLower : ∀ t ∈ Icc a b, ∀ i ∈ shortRangeIndexBlock center radius,
      ∀ j ∈ shortRangeIndexBlock center radius, i ≠ j → c * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤ rate t i j)
    (hMass : ∀ t ∈ Icc a b, |scale * ((∑ i ∈ shortRangeIndexBlock center radius, w t i) -
      (∑ i ∈ shortRangeIndexBlock center radius, f t i))| ≤ massError)
    (hProfile : ∀ t ∈ Icc a b, |scale * f t center - profile t| ≤ approximation)
    (hProfileInt : IntervalIntegrable (fun t => (scale * w t center - profile t)^2) volume a b)
    (hEnergyInt : IntervalIntegrable (fun t => scale * shortRangeDirichletEnergy (rate t) (w t - f t)) volume a b)
    (hEnergy : (∫ t in a..b, scale * shortRangeDirichletEnergy (rate t) (w t - f t)) ≤ energyBound) :
    let sobolev := 2 * ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (4 / c)
    (∫ t in a..b, (scale * w t center - profile t)^2) / (b - a) ≤
      (2 * scale * sobolev) * energyBound / (b - a) +
        (4 * (massError / (2 * (radius : ℝ) + 1))^2 + 2 * approximation^2) := by
  intro sobolev
  have hPoint (t : ℝ) (ht : t ∈ Icc a b) : (scale * w t center - profile t)^2 ≤
      (2 * scale * sobolev) * (scale * shortRangeDirichletEnergy (rate t) (w t - f t)) +
        (4 * (massError / (2 * (radius : ℝ) + 1))^2 + 2 * approximation^2) := by
    let v := w t center - f t center
    let e := scale * f t center - profile t
    have hRawMass : |(∑ i ∈ shortRangeIndexBlock center radius, w t i) -
        (∑ i ∈ shortRangeIndexBlock center radius, f t i)| ≤ massError / scale := by
      apply (le_div_iff₀ hScale).mpr
      rw [mul_comm,← abs_of_nonneg hScale.le,← abs_mul]
      exact hMass t ht
    have hV := sq_shortRange_wf_sub_le_energy_add_mass (rate t) (w t) (f t) center radius hLeft hRight hc
      (div_nonneg hMassError hScale.le) (hRate t ht) (hLower t ht) hRawMass
    have hE : e^2 ≤ approximation^2 := by
      rw [← sq_abs e]
      exact (sq_le_sq₀ (abs_nonneg _) hApprox).mpr (hProfile t ht)
    have hSplit : (scale * w t center - profile t)^2 ≤ 2 * scale^2 * v^2 + 2 * e^2 := by
      rw [show scale * w t center - profile t = scale * v + e by unfold v e; ring]
      nlinarith only [sq_nonneg (scale * v - e)]
    refine hSplit.trans ((add_le_add (mul_le_mul_of_nonneg_left hV (by positivity))
      (mul_le_mul_of_nonneg_left hE (by norm_num))).trans_eq ?_)
    change 2 * scale^2 * (sobolev * shortRangeDirichletEnergy (rate t) (w t - f t) +
      2 * ((massError / scale) / (2 * (radius : ℝ) + 1))^2) + 2 * approximation^2 = _
    have hEq : scale * ((massError / scale) / (2 * (radius : ℝ) + 1)) =
        massError / (2 * (radius : ℝ) + 1) := by rw [← mul_div_assoc, mul_div_cancel₀ _ hScale.ne']
    have hSq : scale^2 * ((massError / scale) / (2 * (radius : ℝ) + 1))^2 =
        (massError / (2 * (radius : ℝ) + 1))^2 := by rw [← mul_pow,hEq]
    calc
      _ = (2 * scale * sobolev) * (scale * shortRangeDirichletEnergy (rate t) (w t - f t)) +
          4 * (scale^2 * ((massError / scale) / (2 * (radius : ℝ) + 1))^2) + 2 * approximation^2 := by ring
      _ = _ := by rw [hSq]; ring
  exact integral_shortRangeAveragedErrorSq_le hab (by unfold sobolev; positivity) hProfileInt hEnergyInt hPoint hEnergy

end LevyProbe
