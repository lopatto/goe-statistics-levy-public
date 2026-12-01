module

public import Gaussian.DysonClusterRadiusStep
public import Gaussian.ShortRangeWeightedTaylor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The scalar Taylor decomposition for a test of the cluster radius. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

theorem abs_sub_dysonCluster_taylorStep_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) {M : ℝ} (h₁ : ∀ x, |deriv f x| ≤ M)
    (h₂ : ∀ x, |deriv (deriv f) x| ≤ M) (h₃ : ∀ x, |iteratedDeriv 3 f x| ≤ M)
    (x y L V D E : ℝ) (hStep : y-x = L+V+D+E) :
    |f y-f x-deriv f x*(L+V+D)-deriv (deriv f) x*L^2/2| ≤
      M*(|y-x|^3/6+|E|+|(y-x)^2-L^2|/2) := by
  let T := f y-f x-deriv f x*(y-x)-deriv (deriv f) x*(y-x)^2/2
  have hT : |T| ≤ M*|y-x|^3/6 := by
    have h := TauCeti.abs_sub_taylorWithinEval_le (n := 2) (x₀ := x) (x := y)
      (fun t _ => hf.contDiffAt) (fun t _ => h₃ t)
    rw [TauCeti.taylorWithinEval_univ_two] at h
    have he : T = f y-(f x+deriv f x*(y-x)+1/2*deriv (deriv f) x*(y-x)^2) := by dsimp only [T]; ring
    rw [he]
    norm_num [Nat.factorial] at h ⊢
    exact h
  have he : f y-f x-deriv f x*(L+V+D)-deriv (deriv f) x*L^2/2 =
      (T+deriv f x*E)+deriv (deriv f) x*((y-x)^2-L^2)/2 := by
    unfold T
    have h := congrArg (fun t => deriv f x*t) hStep
    linear_combination h
  rw [he]
  calc
    _ ≤ (|T|+|deriv f x*E|)+|deriv (deriv f) x*((y-x)^2-L^2)/2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (M*|y-x|^3/6+M*|E|)+M*|(y-x)^2-L^2|/2 := by
      rw [abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact add_le_add (add_le_add hT (mul_le_mul_of_nonneg_right (h₁ x) (abs_nonneg _)))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h₂ x) (abs_nonneg _)) (by norm_num))
    _ = _ := by ring

/-- The linear Brownian term, pure-noise radius and first-order drift are
retained in the cluster Taylor expansion. The mixed and drift-square terms
appear in the explicit error. -/
theorem abs_sub_dysonCluster_radius_taylorStep_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M : ℝ} (h₁ : ∀ x, |deriv f x| ≤ M)
    (h₂ : ∀ x, |deriv (deriv f) x| ≤ M) (h₃ : ∀ x, |iteratedDeriv 3 f x| ≤ M)
    (x b d : ι → ℝ) :
    let R := dysonClusterRadiusSq x
    let R' := dysonClusterRadiusSq (x+b+d)
    let L := 2*dysonClusterCenteredDot x b
    let V := dysonClusterRadiusSq b
    let D := 2*dysonClusterCenteredDot x d
    let E := 2*dysonClusterCenteredDot b d+dysonClusterRadiusSq d
    |f R'-f R-deriv f R*(L+V+D)-deriv (deriv f) R*L^2/2| ≤
      M*(|R'-R|^3/6+|E|+|(R'-R)^2-L^2|/2) := by
  intro R R' L V D E
  exact abs_sub_dysonCluster_taylorStep_le hf h₁ h₂ h₃ R R' L V D E (dysonClusterRadiusSq_step x b d)

end LevyProbe
