module

public import Gaussian.DysonClusterRemainderExpectation
public import Gaussian.DysonClusterPredictableCancellation
import Mathlib.Tactic.Ring

/-! The exact generator, centered noise and drift rectangle error of a radial step. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- Brownian generator of the radial test along a given instantaneous drift. -/
def dysonClusterTestGenerator (f : ℝ → ℝ) (v : ℝ) (x r : ι → ℝ) : ℝ :=
  let R := dysonClusterRadiusSq x
  deriv f R*((Fintype.card ι-1:ℝ)*v+2*dysonClusterCenteredDot x r)+
    deriv (deriv f) R*(4*v*R)/2

/-- The fresh linear and two centered quadratic noise terms. -/
def dysonClusterTestNoise (f : ℝ → ℝ) (v : ℝ) (x b : ι → ℝ) : ℝ :=
  let R := dysonClusterRadiusSq x
  let L := 2*dysonClusterCenteredDot x b
  deriv f R*(L+(dysonClusterRadiusSq b-(Fintype.card ι-1:ℝ)*v))+
    deriv (deriv f) R*(L^2-4*v*R)/2

/-- The remaining error from replacing the integrated drift by a left rectangle. -/
def dysonClusterDriftRectangle (f : ℝ → ℝ) (h : ℝ) (x d r : ι → ℝ) : ℝ :=
  deriv f (dysonClusterRadiusSq x)*(2*dysonClusterCenteredDot x (d-h • r))

theorem dysonClusterCenteredDot_sub (x y z : ι → ℝ) :
    dysonClusterCenteredDot x (y-z) =
      dysonClusterCenteredDot x y-dysonClusterCenteredDot x z := by
  simp only [dysonClusterCenteredDot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem dysonClusterTest_step_eq (f : ℝ → ℝ) (v h : ℝ) (x b d r : ι → ℝ) :
    f (dysonClusterRadiusSq (x+b+d))-f (dysonClusterRadiusSq x) =
      dysonClusterTestNoise f (v*h) x b+h*dysonClusterTestGenerator f v x r+
        dysonClusterTaylorRemainder f x b d+dysonClusterDriftRectangle f h x d r := by
  unfold dysonClusterTestNoise dysonClusterTestGenerator dysonClusterTaylorRemainder dysonClusterDriftRectangle
  rw [dysonClusterCenteredDot_sub,show h • r = (fun i => h*r i) from rfl,
    dysonClusterCenteredDot_smul]
  dsimp only
  ring

theorem dysonCluster_test_linear_eq (x b : ι → ℝ) :
    (∑ i, (2*(x i-dysonClusterCenter x))*b i) = 2*dysonClusterCenteredDot x b := by
  unfold dysonClusterCenteredDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dysonCluster_test_sum_linear_sq_eq (x : ι → ℝ) :
    (∑ i, (2*(x i-dysonClusterCenter x))^2) = 4*dysonClusterRadiusSq x := by
  unfold dysonClusterRadiusSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end LevyProbe
