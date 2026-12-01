module

public import Gaussian.ShortRangeRecenteredEquation
public import Gaussian.ShortRangeAnchoredColumn

/-! The actual recentered drift on the compact window, with adapted continuous coefficients. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace LevyProbe

variable {n : ℕ} {T : ℝ≥0}

/-- Shortened repulsion, exterior force, and the common center velocity. -/
def shortRangeAnchoredDrift (J : Fin n → Finset (Fin n)) (N : ℝ)
    (x F : Fin n → ℝ) (θ : ℝ) (i : Fin n) : ℝ :=
  shortRangeMaskedDysonRepulsion J N x i+F i-θ

/-- Collision-free path regularity gives continuous particle drift on the whole
endpoint-clamped trajectory. -/
theorem continuous_shortRangeAnchoredDrift
    (J : Fin n → Finset (Fin n)) (N : ℝ) (X : DysonWindowPath n T)
    (hX : X ∈ shortRangeDistinctParticlePaths n 0 T)
    (F : ℝ → Fin n → ℝ) (θ : ℝ → ℝ)
    (hF : Continuous F) (hθ : Continuous θ) (i : Fin n) :
    Continuous (fun s => shortRangeAnchoredDrift J N (extendDysonWindowPath (NNReal.coe_nonneg T) X s)
      (F s) (θ s) i) := by
  let hT := NNReal.coe_nonneg T
  let Y := shortRangeMaskedRepulsionPath J N X
  have hEq (s : ℝ) : shortRangeMaskedDysonRepulsion J N (extendDysonWindowPath hT X s) i =
      extendDysonWindowPath hT Y s i :=
    (congrFun (shortRangeMaskedRepulsionPath_eval_of_simple J N hX (projIcc (0:ℝ) T hT s)) i).symm
  unfold shortRangeAnchoredDrift
  simp_rw [hEq]
  exact (((continuous_apply i).comp (continuous_extendDysonWindowPath hT Y)).add
    ((continuous_apply i).comp hF)).sub hθ

/-- The particle drift uses only the snapshot, exterior force, and common velocity at
the same date, and is measurable with respect to any past containing those observations. -/
theorem measurable_shortRangeAnchoredDrift {Ω : Type*} [MeasurableSpace Ω]
    (J : Fin n → Finset (Fin n)) (N : ℝ) (x F : Ω → Fin n → ℝ) (θ : Ω → ℝ)
    (hx : Measurable x) (hF : Measurable F) (hθ : Measurable θ) (i : Fin n) :
    Measurable (fun ω => shortRangeAnchoredDrift J N (x ω) (F ω) (θ ω) i) := by
  unfold shortRangeAnchoredDrift shortRangeMaskedDysonRepulsion
  apply Measurable.sub (Measurable.add _ ((measurable_pi_apply i).comp hF)) hθ
  apply Measurable.const_mul
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (((measurable_pi_apply i).comp hx).sub ((measurable_pi_apply j).comp hx)).inv

end LevyProbe
