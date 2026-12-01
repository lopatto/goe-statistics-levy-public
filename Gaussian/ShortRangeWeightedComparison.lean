module

public import Gaussian.ShortRangeNearGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted residual estimate for the sampled continuum solution. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the signed generator and drift errors in
comparing the discrete evolution with the sampled continuum smoothing.
The close jumps contribute a chosen fraction of the full Dirichlet
energy. The annular generator quadrature and the annular drift
cancellation contribute only in their weighted norms. This is the
deterministic comparison in LSY v4 (3.145) and (3.154). -/
theorem abs_sum_mul_shortRangeResidual_le (near far : ι → ι → ℝ)
    (z v f g curvature degree continuum generatorError driftError extra : ι → ℝ)
    {scale tolerance : ℝ} (hScale : 0 ≤ scale) (hTol : 0 < tolerance)
    (hAnti : ∀ i j, near j i = -near i j)
    (hGap : ∀ i j, near i j ≠ 0 → near i j * (z i - z j) = 1)
    (hCount : ∀ i, ((Finset.univ.filter (fun j => near i j ≠ 0)).card : ℝ) ≤ degree i)
    (hCurv : ∀ i, 0 ≤ curvature i)
    (hLocal : ∀ i j, near i j ≠ 0 → |(g i - g j) * near i j| ≤ curvature i)
    (hTaylor : ∀ i j, near i j ≠ 0 →
      |f j - f i + g i * (z i - z j)| ≤ curvature i * (z i - z j)^2)
    (hFarGenerator : ∀ i,
      |scale * shortRangeGenerator (fun i j => (far i j)^2) f i - continuum i| ≤ generatorError i)
    (hFarDrift : ∀ i, |∑ j, far i j| ≤ driftError i) :
    let rate (i j : ι) := scale * ((near i j)^2 + (far i j)^2)
    let drift (i : ι) := scale * (∑ j, (near i j + far i j)) + extra i
    |∑ i, v i * (shortRangeGenerator rate f i - continuum i - g i * drift i)| ≤
      tolerance * shortRangeDirichletEnergy rate v +
        scale * ((∑ i, degree i * (g i)^2) / (4 * tolerance) +
          2 * (∑ i, degree i * (|v i| * curvature i))) +
        ∑ i, |v i| * (generatorError i + |g i| * (scale * driftError i + |extra i|)) := by
  let A (i j : ι) := (near i j)^2
  let B (i j : ι) := (far i j)^2
  let rate (i j : ι) := scale * (A i j + B i j)
  let drift (i : ι) := scale * (∑ j, (near i j + far i j)) + extra i
  let close (i : ι) := shortRangeGenerator A f i - g i * ∑ j, near i j
  let residual (i : ι) := scale * shortRangeGenerator B f i - continuum i -
    g i * (scale * (∑ j, far i j) + extra i)
  let bound (i : ι) := generatorError i + |g i| * (scale * driftError i + |extra i|)
  let error := (∑ i, degree i * (g i)^2) / (4 * tolerance) +
    2 * (∑ i, degree i * (|v i| * curvature i))
  have hClose : |∑ i, v i * close i| ≤ tolerance * shortRangeDirichletEnergy A v + error := by
    have h := abs_sum_mul_nearGenerator_sub_drift_le near z v f g curvature degree hAnti hGap hTol
      hCount hCurv hLocal hTaylor
    change _ ≤ tolerance * shortRangeDirichletEnergy A v + error
    change |∑ i, v i * close i| ≤ _ at h
    linarith only [h]
  have hE : scale * shortRangeDirichletEnergy A v ≤ shortRangeDirichletEnergy rate v := by
    simp only [shortRangeDirichletEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (far i j))) hScale)
      (sq_nonneg _)
  have hPoint (i : ι) : |residual i| ≤ bound i := by
    have hDrift : |scale * (∑ j, far i j) + extra i| ≤ scale * driftError i + |extra i| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg hScale]
      exact mul_le_mul_of_nonneg_left (hFarDrift i) hScale
    unfold residual bound
    refine (abs_sub _ _).trans (add_le_add (hFarGenerator i) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hDrift (abs_nonneg _)
  have hResidual : |∑ i, v i * residual i| ≤ ∑ i, |v i| * bound i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hPoint i) (abs_nonneg _))
  have hGen (i : ι) : shortRangeGenerator rate f i =
      scale * (shortRangeGenerator A f i + shortRangeGenerator B f i) := by
    simp only [shortRangeGenerator, rate, ← Finset.sum_add_distrib, ← add_mul, mul_assoc, Finset.mul_sum]
  have hSplit (i : ι) : shortRangeGenerator rate f i - continuum i - g i * drift i =
      scale * close i + residual i := by
    rw [hGen]
    unfold close residual drift
    rw [Finset.sum_add_distrib]
    ring
  change |∑ i, v i * (shortRangeGenerator rate f i - continuum i - g i * drift i)| ≤
    tolerance * shortRangeDirichletEnergy rate v + scale * error + ∑ i, |v i| * bound i
  simp_rw [hSplit, mul_add, Finset.sum_add_distrib]
  rw [show (∑ i, v i * (scale * close i)) = scale * (∑ i, v i * close i) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  calc
    _ ≤ scale * |∑ i, v i * close i| + |∑ i, v i * residual i| := by
      have h := abs_add_le (scale * ∑ i, v i * close i) (∑ i, v i * residual i)
      rwa [abs_mul, abs_of_nonneg hScale] at h
    _ ≤ _ := by
      have hC := mul_le_mul_of_nonneg_left hClose hScale
      have hEn := mul_le_mul_of_nonneg_left hE hTol.le
      nlinarith only [hC, hEn, hResidual]

end LevyProbe
