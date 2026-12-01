module

public import Gaussian.DysonDiffusionDilation
public import Gaussian.DysonSolutionGraph
public import Gaussian.ShortRangeRankTimeProjection

/-! Parabolic space-time scaling on the measurable compact Dyson solution graph. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Space dilation and its corresponding inverse quadratic time map as a
continuous linear operation on compact paths. -/
def dysonWindowDilation {n : ℕ} {T : ℝ} (a : ℝ) (ha : 0 < a) :
    DysonWindowPath n T →L[ℝ] DysonWindowPath n (a^2*T) := by
  let τ : C(Icc (0:ℝ) (a^2*T),Icc (0:ℝ) T) :=
    ⟨fun t => ⟨t.val/a^2,div_nonneg t.property.1 (sq_nonneg a),
      (div_le_iff₀ (by positivity : 0 < a^2)).2 (by simpa only [mul_comm T] using t.property.2)⟩,
      (continuous_subtype_val.div_const _).subtype_mk _⟩
  exact a • shortRangeRankTimeProjection τ (id : Fin n → Fin n)

theorem dysonWindowDilation_apply {n : ℕ} {T : ℝ} (a : ℝ) (ha : 0 < a)
    (X : DysonWindowPath n T) (u : Icc (0:ℝ) (a^2*T)) (i : Fin n) :
    dysonWindowDilation a ha X u i = a*X
      ⟨u.val/a^2,div_nonneg u.property.1 (sq_nonneg a),
        (div_le_iff₀ (by positivity : 0 < a^2)).2 (by simpa only [mul_comm T] using u.property.2)⟩ i := rfl

/-- The compact solution graph is equivariant under the original
parabolic space-time scaling. -/
theorem dysonWindowSolutionGraph_dilate {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a)
    {d : Fin n → ℝ} {B X : DysonWindowPath n T}
    (hX : ((d,B),X) ∈ dysonWindowSolutionGraph n hT) :
    ((a • d,dysonWindowDilation a ha B),dysonWindowDilation a ha X) ∈
      dysonWindowSolutionGraph n (mul_nonneg (sq_nonneg a) hT) := by
  let U := a^2*T
  let hU : 0 ≤ U := mul_nonneg (sq_nonneg a) hT
  let Y := dysonWindowDilation a ha X
  let C := dysonWindowDilation a ha B
  let x := extendDysonWindowPath hT X
  let b := extendDysonWindowPath hT B
  let hA : 0 < a^2 := by positivity
  have hInitial : x 0 = d := hX.1
  have hSol : DysonPathOn T b x := hX.2
  have hScaled := hSol.dilate ha
  have hEval (F : DysonWindowPath n T) {t : ℝ} (ht : t ∈ Icc 0 U) :
      extendDysonWindowPath hU (dysonWindowDilation a ha F) t =
        a • extendDysonWindowPath hT F (t/a^2) := by
    have hRatio : t/a^2 ∈ Icc 0 T :=
      ⟨div_nonneg ht.1 hA.le,(div_le_iff₀ hA).2 (by simpa only [mul_comm T] using ht.2)⟩
    rw [extendDysonWindowPath_of_mem hU _ ht,extendDysonWindowPath_of_mem hT _ hRatio]
    rfl
  change extendDysonWindowPath hU Y 0 = a • d ∧
    DysonPathOn U (extendDysonWindowPath hU C) (extendDysonWindowPath hU Y)
  constructor
  · rw [hEval X (left_mem_Icc.2 hU),zero_div]
    exact congrArg (a • ·) hInitial
  · refine ⟨(continuous_extendDysonWindowPath hU Y).continuousOn,?_,?_⟩
    · intro t ht
      rw [hEval X ht]
      exact hScaled.strictMono t ht
    · intro t ht i
      have hEq := hScaled.integral_eq t ht i
      have hInt : (∫ v in (0:ℝ)..t, dysonRepulsion (extendDysonWindowPath hU Y v) i) =
          ∫ v in (0:ℝ)..t, dysonRepulsion (a • x (v/a^2)) i := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le ht.1] at hv
        change dysonRepulsion (extendDysonWindowPath hU (dysonWindowDilation a ha X) v) i = _
        rw [hEval X ⟨hv.1,hv.2.trans ht.2⟩]
      change extendDysonWindowPath hU (dysonWindowDilation a ha X) t i =
        extendDysonWindowPath hU (dysonWindowDilation a ha X) 0 i+
        extendDysonWindowPath hU (dysonWindowDilation a ha B) t i+_
      rw [hEval X ht,hEval X (left_mem_Icc.2 hU),hEval B ht,hInt]
      exact hEq

end LevyProbe
