module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Drift, centered noise and error in a time-dependent scalar mesh step. -/

@[expose] public section

namespace LevyProbe

/-- Separating the drift and centered Brownian terms in a time-dependent
Taylor increment only adds the position and quadratic variation errors. -/
theorem abs_time_space_itoStepRemainder_le
    (u U x X ft fx fxx r b σ Δ : ℝ) :
    let drift := ft + fx*r + fxx*σ^2/2
    let noise := fx*σ*b + (fxx*σ^2/2)*(b^2-Δ)
    |U-u-drift*Δ-noise| ≤
      |U-u-ft*Δ-fx*(X-x)-fxx*(X-x)^2/2| +
        |fx| * |X-x-σ*b-r*Δ| + (|fxx|/2)*|(X-x)^2-(σ*b)^2| := by
  intro drift noise
  let A := U-u-ft*Δ-fx*(X-x)-fxx*(X-x)^2/2
  let B := fx*(X-x-σ*b-r*Δ)
  let C := (fxx/2)*((X-x)^2-(σ*b)^2)
  rw [show U-u-drift*Δ-noise = A+B+C by dsimp only [drift, noise, A, B, C]; ring]
  calc
    _ ≤ |A+B|+|C| := abs_add_le _ _
    _ ≤ |A|+|B|+|C| := add_le_add_left (abs_add_le _ _) _
    _ = _ := by
      dsimp only [A, B, C]
      simp only [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]

/-- `universalityperturbation2`: the pathwise mesh version of the scalar
squared error increment in LSY v4 (3.121). Here `d` is the short-range
amplitude drift and `r` is the particle drift; `b` is the unscaled Brownian
increment. -/
theorem abs_time_space_itoErrorSquareStep_le
    (w W u U ft fx fxx d r b σ Δ : ℝ) :
    let v := w-u
    let V := W-U
    let fDrift := ft + fx*r + fxx*σ^2/2
    let fNoise := fx*σ*b + (fxx*σ^2/2)*(b^2-Δ)
    let drift := 2*v*(d-fDrift) + fx^2*σ^2
    let noise := -2*v*fx*σ*b + (fx^2*σ^2-v*fxx*σ^2)*(b^2-Δ)
    |V^2-v^2-drift*Δ-noise| ≤
      2*|v| * (|W-w-d*Δ| + |U-u-fDrift*Δ-fNoise|) +
        |V-v+fx*σ*b| * |V-v-fx*σ*b| := by
  intro v V fDrift fNoise drift noise
  let A := W-w-d*Δ
  let B := U-u-fDrift*Δ-fNoise
  let C := (V-v+fx*σ*b)*(V-v-fx*σ*b)
  have hDecomp : V^2-v^2-drift*Δ-noise = 2*v*(A-B)+C := by
    dsimp only [drift, noise, A, B, C, fDrift, fNoise, v, V]
    ring
  rw [hDecomp]
  calc
    _ ≤ |2*v*(A-B)| + |C| := abs_add_le _ _
    _ ≤ 2*|v| * (|A|+|B|) + |C| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (abs_sub A B) (by positivity)) _
    _ = _ := by rw [show |C| = |V-v+fx*σ*b| * |V-v-fx*σ*b| from abs_mul _ _]

end LevyProbe
