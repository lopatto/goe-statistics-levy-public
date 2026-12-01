module

public import Gaussian.ShortRangeNash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The deterministic drift appearing in the Itô square of the particle smoothing error. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the ordered-edge Dirichlet energy is the
leading drift of the squared comparison error, and the second derivative
and noise terms enter with the exact Brownian variance coefficient.
This is the drift in LSY v4 (3.121)–(3.126). -/
theorem sum_shortRangeItoEnergyDrift_eq (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (w f timeDeriv grad hess particleDrift : ι → ℝ)
    (variance : ℝ) :
    let v := w - f
    let residual (i : ι) := shortRangeGenerator rate f i - timeDeriv i - grad i * particleDrift i
    (∑ i, (2 * v i * (shortRangeGenerator rate w i -
      (timeDeriv i + grad i * particleDrift i + hess i * variance / 2)) + (grad i)^2 * variance)) =
      -shortRangeDirichletEnergy rate v + 2 * (∑ i, v i * residual i) -
        variance * (∑ i, v i * hess i) + variance * (∑ i, (grad i)^2) := by
  let v := w - f
  let R (i : ι) := shortRangeGenerator rate f i - timeDeriv i - grad i * particleDrift i
  have hGen (i : ι) : shortRangeGenerator rate w i =
      shortRangeGenerator rate v i + shortRangeGenerator rate f i := by
    have h := congrFun (shortRangeGenerator_sub rate w f) i
    change shortRangeGenerator rate v i =
      shortRangeGenerator rate w i - shortRangeGenerator rate f i at h
    linarith only [h]
  have hTerm (i : ι) :
      2 * v i * (shortRangeGenerator rate w i -
        (timeDeriv i + grad i * particleDrift i + hess i * variance / 2)) + (grad i)^2 * variance =
      2 * (v i * shortRangeGenerator rate v i) + 2 * (v i * R i) -
        variance * (v i * hess i) + variance * (grad i)^2 := by
    rw [hGen]
    dsimp only [R]
    ring
  change (∑ i, (2 * v i * (shortRangeGenerator rate w i -
    (timeDeriv i + grad i * particleDrift i + hess i * variance / 2)) + (grad i)^2 * variance)) =
      -shortRangeDirichletEnergy rate v + 2 * (∑ i, v i * R i) -
        variance * (∑ i, v i * hess i) + variance * (∑ i, (grad i)^2)
  simp_rw [hTerm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_mul_shortRangeGenerator_eq rate hSym, shortRangeDirichletEnergy]
  ring

/-- `universalityperturbation2`: the sampled-generator residual estimate
and summable derivative bounds give a dissipative upper bound on the
full weighted Itô drift (LSY v4 (3.113)–(3.114)). -/
theorem sum_shortRangeItoEnergyDrift_le (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (w f timeDeriv grad hess particleDrift : ι → ℝ)
    {variance tolerance generatorError hessMass gradEnergy : ℝ} (hVariance : 0 ≤ variance)
    (hResidual : |∑ i, (w i - f i) *
        (shortRangeGenerator rate f i - timeDeriv i - grad i * particleDrift i)| ≤
      tolerance * shortRangeDirichletEnergy rate (w - f) + generatorError)
    (hHess : (∑ i, |w i - f i| * |hess i|) ≤ hessMass)
    (hGrad : (∑ i, (grad i)^2) ≤ gradEnergy) :
    let v := w - f
    (∑ i, (2 * v i * (shortRangeGenerator rate w i -
      (timeDeriv i + grad i * particleDrift i + hess i * variance / 2)) + (grad i)^2 * variance)) ≤
      -(1 - 2 * tolerance) * shortRangeDirichletEnergy rate v +
        2 * generatorError + variance * (hessMass + gradEnergy) := by
  dsimp only
  rw [sum_shortRangeItoEnergyDrift_eq rate hSym w f timeDeriv grad hess particleDrift variance]
  have hRes := (le_abs_self _).trans hResidual
  have hHessAbs : (∑ i, -((w i - f i) * hess i)) ≤ hessMass := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => ?_).trans hHess
    rw [← abs_mul]
    exact neg_le_abs _
  have hHess' := mul_le_mul_of_nonneg_left hHessAbs hVariance
  rw [Finset.sum_neg_distrib] at hHess'
  have hGrad' := mul_le_mul_of_nonneg_left hGrad hVariance
  simp only [Pi.sub_apply] at *
  nlinarith only [hRes, hHess', hGrad']

/-- `universalityperturbation2`: weighted quadratic variation of the
square-error martingale is controlled by uniform error and gradient
bounds and the sampled absolute gradient mass (LSY v4 (3.155)). -/
theorem sum_mul_sq_mul_sq_le_of_abs_bound (v g : ι → ℝ) {V G L : ℝ}
    (hV : 0 ≤ V) (hG : 0 ≤ G) (hv : ∀ i, |v i| ≤ V)
    (hg : ∀ i, |g i| ≤ G) (hMass : (∑ i, |g i|) ≤ L) :
    (∑ i, (v i)^2 * (g i)^2) ≤ V^2 * G * L := by
  have hi (i : ι) : (v i)^2 * (g i)^2 ≤ V^2 * G * |g i| := by
    have h₁ : (v i)^2 ≤ V^2 := by
      rw [← sq_abs (v i)]
      exact (sq_le_sq₀ (abs_nonneg _) hV).mpr (hv i)
    have h₂ : (g i)^2 ≤ G * |g i| := by
      rw [← sq_abs (g i), pow_two]
      exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
    have h := mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
    rwa [← mul_assoc] at h
  calc
    _ ≤ ∑ i, V^2 * G * |g i| := Finset.sum_le_sum fun i _ => hi i
    _ = V^2 * G * (∑ i, |g i|) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (mul_nonneg (sq_nonneg _) hG)

end LevyProbe
