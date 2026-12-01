module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-! The fixed point and residual bound from the two-point small-energy
linearization, on a closed ball where the original nonlinear map is defined. -/

@[expose] public section

open Metric Set
open scoped NNReal

namespace LevyProbe

/-- A residual with an invertible reference derivative and sufficiently
small two-point error has a unique zero in the ball. The same contraction
controls the distance to that zero by the residual at every point of the ball. -/
theorem exists_residual_zero_and_error_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : E ≃L[ℂ] E) (F : E → E) (seed : E) {r e : ℝ} (hr : 0 ≤ r)
    (hSlope : ∀ x ∈ closedBall seed r, ∀ y ∈ closedBall seed r,
      ‖F x-F y-u (x-y)‖ ≤ e*‖x-y‖)
    (hSmall : ‖u.symm.toContinuousLinearMap‖*e ≤ 1/2)
    (hDisplacement : ‖u.symm (F seed)‖ ≤ r/2) :
    ∃ y ∈ closedBall seed r, F y = 0 ∧
      ∀ x ∈ closedBall seed r, ‖x-y‖ ≤ 2*‖u.symm.toContinuousLinearMap‖*‖F x‖ := by
  let Φ (x : E) := x-u.symm (F x)
  let B := closedBall seed r
  have hSeed : seed ∈ B := mem_closedBall_self hr
  have hStep (x : E) : x-Φ x = u.symm (F x) := by dsimp [Φ]; abel
  have hStep' (x : E) : Φ x-x = -u.symm (F x) := by dsimp [Φ]; abel
  have hL (x : E) (hx : x ∈ B) (y : E) (hy : y ∈ B) :
      ‖Φ x-Φ y‖ ≤ (1/2:ℝ)*‖x-y‖ := by
    have heq : Φ x-Φ y = -u.symm (F x-F y-u (x-y)) := by
      simp only [Φ,map_sub,ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [heq,norm_neg]
    calc
      _ ≤ ‖u.symm.toContinuousLinearMap‖*‖F x-F y-u (x-y)‖ :=
        u.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖u.symm.toContinuousLinearMap‖*(e*‖x-y‖) :=
        mul_le_mul_of_nonneg_left (hSlope x hx y hy) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hSmall (norm_nonneg _)
  have hMaps : MapsTo Φ B B := by
    intro x hx
    have hx' : ‖x-seed‖ ≤ r := by simpa [B,dist_eq_norm] using hx
    change dist (Φ x) seed ≤ r
    rw [dist_eq_norm]
    have hMove : ‖Φ seed-seed‖ ≤ r/2 := by
      rw [hStep',norm_neg]
      exact hDisplacement
    have hSum := norm_add_le (Φ x-Φ seed) (Φ seed-seed)
    rw [sub_add_sub_cancel] at hSum
    linarith [hL x hx seed hSeed]
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hContract : ContractingWith k (hMaps.restrict Φ B B) := by
    constructor
    · change (1/2:ℝ) < 1
      norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (Φ x) (Φ y) ≤ (1/2:ℝ)*dist (x:E) (y:E)
      simpa only [dist_eq_norm] using hL x x.property y y.property
  have hComplete : IsComplete B := isClosed_closedBall.isComplete
  obtain ⟨y,hy,hyFix,_,_⟩ := ContractingWith.exists_fixedPoint' hComplete hMaps hContract
    hSeed (edist_ne_top _ _)
  have hY : F y = 0 := by
    apply u.symm.injective
    rw [map_zero]
    have h := congrArg (fun a : E => a-y) hyFix.eq
    simpa only [hStep',sub_self,neg_eq_zero] using h
  refine ⟨y,hy,hY,fun x hx => ?_⟩
  have hSum := norm_add_le (x-Φ x) (Φ x-Φ y)
  rw [sub_add_sub_cancel,hyFix.eq,hStep] at hSum
  have hNorm : ‖u.symm (F x)‖ ≤ ‖u.symm.toContinuousLinearMap‖*‖F x‖ :=
    u.symm.toContinuousLinearMap.le_opNorm _
  have hClose := hL x hx y hy
  rw [hyFix.eq] at hClose
  nlinarith

end LevyProbe
