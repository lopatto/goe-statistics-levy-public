module

public import Gaussian.DysonClusterRemainderBounds
public import Gaussian.DysonClusterRemainderIntegration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One finite polynomial envelope dominates the Taylor remainder of the cluster radius. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

private theorem dysonClusterStepErrorEnvelope_eq (p d : ℝ) :
    dysonClusterStepErrorEnvelope p d = p^3+p^4+p^5+p^6+d*p+d*p^2 := by
  have h : Finset.Icc (3:ℕ) 6 = {3,4,5,6} := by decide
  unfold dysonClusterStepErrorEnvelope
  rw [h]
  norm_num [Finset.sum_insert]
  ring

theorem dysonClusterStepErrorEnvelope_nonneg {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) :
    0 ≤ dysonClusterStepErrorEnvelope p d := by
  rw [dysonClusterStepErrorEnvelope_eq]
  positivity

private theorem dysonClusterTaylorPolynomial_le {p d A : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hA : 0 ≤ A) :
    A^3*(p+p^2)^3/6+A*d*p+A^2*(p^2+d)*(p+p^2) ≤
      (A^3+A^2+A)*dysonClusterStepErrorEnvelope p d := by
  rw [dysonClusterStepErrorEnvelope_eq]
  let F := p^3+p^4+p^5+p^6+d*p+d*p^2
  change _ ≤ (A^3+A^2+A)*F
  have hCube : (p+p^2)^3/6 ≤ F := by
    calc
      _ = p^3/6+p^4/2+p^5/2+p^6/6 := by ring
      _ ≤ F := by
        dsimp only [F]
        linarith only [pow_nonneg hp 3, pow_nonneg hp 4, pow_nonneg hp 5,
          pow_nonneg hp 6, mul_nonneg hd hp, mul_nonneg hd (sq_nonneg p)]
  have hMix : d*p ≤ F := by
    dsimp only [F]
    linarith only [pow_nonneg hp 3, pow_nonneg hp 4, pow_nonneg hp 5,
      pow_nonneg hp 6, mul_nonneg hd (sq_nonneg p)]
  have hSquare : (p^2+d)*(p+p^2) ≤ F := by
    calc
      _ = p^3+p^4+d*p+d*p^2 := by ring
      _ ≤ F := by dsimp only [F]; linarith only [pow_nonneg hp 5, pow_nonneg hp 6]
  calc
    _ = A^3*((p+p^2)^3/6)+A*(d*p)+A^2*((p^2+d)*(p+p^2)) := by ring
    _ ≤ A^3*F+A*F+A^2*F := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hCube (pow_nonneg hA 3))
      (mul_le_mul_of_nonneg_left hMix hA)) (mul_le_mul_of_nonneg_left hSquare (sq_nonneg A))
    _ = _ := by ring

/-- Absolute Taylor remainder for one step, including both deterministic drift cross terms. -/
theorem abs_sub_dysonCluster_radius_taylorStep_le_envelope {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (h₁ : ∀ x, |deriv f x| ≤ M) (h₂ : ∀ x, |deriv (deriv f) x| ≤ M)
    (h₃ : ∀ x, |iteratedDeriv 3 f x| ≤ M)
    (x b d : ι → ℝ) (hx : ‖x‖ ≤ K) :
    let R := dysonClusterRadiusSq x
    let R' := dysonClusterRadiusSq (x+b+d)
    let L := 2*dysonClusterCenteredDot x b
    let V := dysonClusterRadiusSq b
    let D := 2*dysonClusterCenteredDot x d
    let p := ‖b‖+‖d‖
    let A := 4*(Fintype.card ι:ℝ)*(K+1)
    |f R'-f R-deriv f R*(L+V+D)-deriv (deriv f) R*L^2/2| ≤
      M*(A^3+A^2+A)*dysonClusterStepErrorEnvelope p ‖d‖ := by
  intro R R' L V D p A
  have hp : 0 ≤ p := by unfold p; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have h := abs_sub_dysonCluster_radius_taylorStep_le_polynomial hf hM hK h₁ h₂ h₃ x b d hx
  exact h.trans ((mul_le_mul_of_nonneg_left
    (dysonClusterTaylorPolynomial_le hp (norm_nonneg d) hA) hM).trans_eq (by ring))

end LevyProbe
