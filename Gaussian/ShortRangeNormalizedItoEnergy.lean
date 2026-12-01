module

public import Gaussian.ShortRangeItoEnergyDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized comparison drift and quadratic variation. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the counting normalization used in the
Itô energy bound may be carried through the exact drift identity.
The Hessian and gradient energies are measured in that same normalization. -/
theorem sum_scaled_shortRangeItoEnergyDrift_le (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (w f timeDeriv grad hess particleDrift : ι → ℝ)
    {scale variance tolerance residualError hessMass gradMass : ℝ}
    (hScale : 0 ≤ scale) (hVariance : 0 ≤ variance)
    (hResidual : |scale * (∑ i, (w i - f i) *
        (shortRangeGenerator rate f i - timeDeriv i - grad i * particleDrift i))| ≤
      tolerance * (scale * shortRangeDirichletEnergy rate (w - f)) + residualError)
    (hHess : scale * (∑ i, |w i - f i| * |hess i|) ≤ hessMass)
    (hGrad : scale * (∑ i, (grad i)^2) ≤ gradMass) :
    let v := w - f
    scale * (∑ i, (2 * v i * (shortRangeGenerator rate w i -
      (timeDeriv i + grad i * particleDrift i + hess i * variance / 2)) + (grad i)^2 * variance)) ≤
      -(1 - 2 * tolerance) * (scale * shortRangeDirichletEnergy rate v) +
        2 * residualError + variance * (hessMass + gradMass) := by
  dsimp only
  rw [sum_shortRangeItoEnergyDrift_eq rate hSym w f timeDeriv grad hess particleDrift variance]
  have hRes := (le_abs_self _).trans hResidual
  have hH : scale * (-(∑ i, (w i - f i) * hess i)) ≤ hessMass := by
    refine (mul_le_mul_of_nonneg_left (neg_le_abs _) hScale).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hScale).trans ?_
    simpa only [abs_mul] using hHess
  have hHs := mul_le_mul_of_nonneg_left hH hVariance
  have hGs := mul_le_mul_of_nonneg_left hGrad hVariance
  simp only [Pi.sub_apply] at *
  nlinarith only [hRes, hHs, hGs]

/-- `universalityperturbation2`: the quadratic variation of the
normalized square error has the counting factor `scale²` once the
Brownian variance is `2 * scale`, as in LSY v4 (3.155). -/
theorem sum_shortRangeItoNoiseCoeff_sq_le (v g : ι → ℝ) {scale σ V G mass : ℝ}
    (hScale : 0 ≤ scale) (hVariance : σ^2 = 2 * scale)
    (hV : 0 ≤ V) (hG : 0 ≤ G) (hv : ∀ i, |v i| ≤ V) (hg : ∀ i, |g i| ≤ G)
    (hMass : scale * (∑ i, |g i|) ≤ mass) :
    (∑ i, (-2 * scale * v i * g i * σ)^2) ≤ 8 * scale^2 * V^2 * G * mass := by
  have hPoint (i : ι) : |v i|^2 * |g i|^2 ≤ (V^2 * G) * |g i| := by
    have h₁ := (sq_le_sq₀ (abs_nonneg (v i)) hV).mpr (hv i)
    have h₂ : |g i|^2 ≤ G * |g i| := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
    exact (mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hSum : (∑ i, (v i)^2 * (g i)^2) ≤ (V^2 * G) * ∑ i, |g i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by simpa only [sq_abs] using hPoint i
  have hS := mul_le_mul_of_nonneg_left hSum hScale
  have hNorm : scale * (∑ i, (v i)^2 * (g i)^2) ≤ (V^2 * G) * mass :=
    (hS.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hMass (by positivity))
  calc
    _ = (8 * scale^2) * (scale * ∑ i, (v i)^2 * (g i)^2) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_pow, hVariance]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hNorm (by positivity : 0 ≤ 8 * scale^2)).trans_eq (by ring)

end LevyProbe
