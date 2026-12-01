module

public import Gaussian.DysonSolutionGraph

/-! Translation of a compact Dyson state leaves all reciprocal-gap drifts unchanged. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Translation of every rank by the same real constant. -/
def dysonWindowTranslation {n : ℕ} {T : ℝ} (b : ℝ) (X : DysonWindowPath n T) : DysonWindowPath n T :=
  X+ContinuousMap.const _ (fun _ => b)

@[simp] theorem dysonWindowTranslation_apply {n : ℕ} {T : ℝ} (b : ℝ) (X : DysonWindowPath n T)
    (t : Icc (0:ℝ) T) (i : Fin n) : dysonWindowTranslation b X t i = X t i+b := rfl

private theorem dysonRepulsion_add_const {n : ℕ} (x : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    dysonRepulsion (x+(fun _ => b)) i = dysonRepulsion x i := by
  simp only [dysonRepulsion,Pi.add_apply,add_sub_add_right_eq_sub]

/-- A constant translation of the initial state and observation path
preserves the compact integral equation with the same signal. -/
theorem dysonWindowSolutionGraph_translate {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (b : ℝ)
    {d : Fin n → ℝ} {B X : DysonWindowPath n T}
    (hX : ((d,B),X) ∈ dysonWindowSolutionGraph n hT) :
    ((d+(fun _ => b),B),dysonWindowTranslation b X) ∈ dysonWindowSolutionGraph n hT := by
  let Z := dysonWindowTranslation b X
  let x := extendDysonWindowPath hT X
  let z := extendDysonWindowPath hT Z
  let w := extendDysonWindowPath hT B
  have hG : x 0 = d ∧ DysonPathOn T w x := hX
  have hZ (t : ℝ) : z t = x t+(fun _ => b) := rfl
  change z 0 = d+(fun _ => b) ∧ DysonPathOn T w z
  refine ⟨(hZ 0).trans (congrArg (fun a => a+fun _ => b) hG.1),
    ⟨(continuous_extendDysonWindowPath hT Z).continuousOn,?_,?_⟩⟩
  · intro t ht i j hij
    rw [hZ t]
    exact add_lt_add_left (hG.2.strictMono t ht hij) b
  · intro t ht i
    simp_rw [hZ,dysonRepulsion_add_const,Pi.add_apply]
    rw [hG.2.integral_eq t ht i]
    ring

end LevyProbe
