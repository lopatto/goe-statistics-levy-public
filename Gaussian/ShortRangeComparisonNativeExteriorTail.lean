module

public import Gaussian.ShortRangeDirectedTailWindows
public import Gaussian.ShortRangeCenteredTailGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual kernel's directed tails on the original exterior regions. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- The original large-mask finite-speed event supplies the early
discarded profile mass and the later pointwise exterior weight
inputs from the same source column. -/
theorem ShortRangeDirectedTailOn.comparison_exterior_column
    {n : ℕ} {a b : ℝ} {cutoff center core speed coreRadius nearbyRadius sourceWidth : ℕ}
    {leakage : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hTail : ShortRangeDirectedTailOn a b cutoff center core speed leakage U)
    (source : Fin n) (hSource : Nat.dist source.val center ≤ sourceWidth)
    (hSourceCore : sourceWidth ≤ core) (hNear : 2*speed ≤ nearbyRadius)
    (hCore : sourceWidth+2*speed ≤ coreRadius)
    {s t : ℝ} (hs : (a,s) ∈ shortRangeTimeTriangle a b) (ht : (a,t) ∈ shortRangeTimeTriangle a b)
    (hEarly : (n:ℝ)*(s-a) ≤ (cutoff:ℝ)) (hLate : (n:ℝ)*(t-a) ≤ (cutoff:ℝ)) :
    (∀ i : Fin n, nearbyRadius < Nat.dist source.val i.val → U a s i source ≤ leakage) ∧
    (∀ i : Fin n, i.val ∉ Icc (center-coreRadius) (center+coreRadius) → U a t i source ≤ leakage) := by
  have hSource' := hSource.trans hSourceCore
  constructor
  · intro i hi
    exact hTail a s hs hEarly i source
      (shortRange_centered_tail_case_of_one_inner (hNear.trans_lt hi) (Or.inr hSource'))
  · intro i hi
    have hOut : coreRadius < Nat.dist i.val center := by
      simp only [mem_Icc,not_and_or,not_le] at hi
      unfold Nat.dist
      omega
    have hDist := shortRange_centered_dist_lt_of_le_of_lt hCore hSource hOut
    exact hTail a t ht hLate i source (shortRange_centered_tail_case_of_one_inner hDist (Or.inr hSource'))

/-- Two powers of the count absorb the physical discarded-column
mass, and one power absorbs the pointwise scaled weight. -/
theorem shortRangeComparison_native_exterior_power_budget
    {N W D₁ D : ℝ} (hN : 1 ≤ N) (hW : W ≤ N) (hD₁ : 0 ≤ D₁) :
    let q := N^(-(D+3*D₁+2))
    W*(N*q) ≤ N^(-(D+3*D₁)) ∧ N*q ≤ N^(-D) := by
  intro q
  have hN₀ := zero_lt_one.trans_le hN
  have hq : 0 ≤ q := Real.rpow_nonneg hN₀.le _
  have hWeight : N*q = N^(-(D+3*D₁+1)) := by
    unfold q
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN₀,show (1:ℝ)+(-(D+3*D₁+2)) = -(D+3*D₁+1) by ring]
  refine ⟨?_,?_⟩
  · calc
      _ ≤ N*(N*q) := mul_le_mul_of_nonneg_right hW (mul_nonneg hN₀.le hq)
      _ = N^(-(D+3*D₁)) := by
        rw [hWeight]
        nth_rw 1 [← Real.rpow_one N]
        rw [← Real.rpow_add hN₀,show (1:ℝ)+(-(D+3*D₁+1)) = -(D+3*D₁) by ring]
  · rw [hWeight]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hD₁])

end LevyProbe
