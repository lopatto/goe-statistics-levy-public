module

public import Gaussian.DysonGapBarrier
public import Gaussian.DysonUniformGaps
public import Gaussian.DysonWindowInitialContraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Extend the collision-free Dyson interpolation from a dense set of labels on one path. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Interval NNReal

namespace LevyProbe

/-- The common-signal flow from a dense set of interpolation labels, together with a single
reference whose initial gaps lie below every interpolated start, determines the whole
continuous interpolation with a common positive lower gap bound. -/
theorem exists_dysonWindowInterpolation_of_dense_solutions {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {D : Set (Icc (0:ℝ) 1)} (hD : Dense D)
    {x y : Fin (n+1) → ℝ} {C R : DysonWindowPath (n+1) T} {Z : D → DysonWindowPath (n+1) T}
    (hR : ((dysonLowerGapStart x y,C),R) ∈ dysonWindowSolutionGraph (n+1) hT)
    (hZ : ∀ α, ((dysonInterpolateInitial α.val.val x y,C),Z α) ∈ dysonWindowSolutionGraph (n+1) hT) :
    ∃ γ > 0, ∃ F : Icc (0:ℝ) 1 → DysonWindowPath (n+1) T,
      LipschitzWith ⟨Real.sqrt (∑ i, (x i-y i)^2),Real.sqrt_nonneg _⟩ F ∧
      (∀ α, ((dysonInterpolateInitial α.val x y,C),F α) ∈ dysonWindowSolutionGraph (n+1) hT) ∧
      ∀ α (t : Icc (0:ℝ) T) i, γ ≤ dysonAdjacentGap (F α t) i := by
  let J := Icc (0:ℝ) 1
  let r := extendDysonWindowPath hT R
  let w := extendDysonWindowPath hT C
  have hRP : r 0 = dysonLowerGapStart x y ∧ DysonPathOn T w r := hR
  obtain ⟨γ,hγ,hRG⟩ := hRP.2.exists_pos_uniform_adjacentGap hT
  have hLip := lipschitzWith_dysonWindowPath_of_interpolate hT hZ
  let F : J → DysonWindowPath (n+1) T := hD.extend Z
  have hF := hD.lipschitzWith_extend hLip
  have hAgree (α : D) : F α.val = Z α := hD.extend_eq hLip.continuous α
  have hGap (α : J) (t : Icc (0:ℝ) T) (i : Fin n) : γ ≤ dysonAdjacentGap (F α t) i := by
    let U : Set J := {β | γ ≤ dysonAdjacentGap (F β t) i}
    have hC : Continuous (fun β : J => F β t) := (continuous_eval_const t).comp hF.continuous
    have hU : IsClosed U :=
      isClosed_le continuous_const (((continuous_apply i.succ).comp hC).sub
        ((continuous_apply i.castSucc).comp hC))
    have hSub : D ⊆ U := by
      intro β hβ
      let b : D := ⟨β,hβ⟩
      let z := extendDysonWindowPath hT (Z b)
      have hz : z 0 = dysonInterpolateInitial β.val x y ∧ DysonPathOn T w z := hZ b
      have hInit (j : Fin n) : dysonAdjacentGap (r 0) j ≤ dysonAdjacentGap (z 0) j := by
        rw [hRP.1,hz.1]
        exact dysonAdjacentGap_lowerGapStart_le_interpolate β.property x y j
      change γ ≤ dysonAdjacentGap (F b.val t) i
      rw [hAgree b]
      have hh := (hRG t.val t.property i).trans (hz.2.adjacentGap_le_of_initial hRP.2 hInit t.property i)
      change γ ≤ dysonAdjacentGap (extendDysonWindowPath hT (Z b) t.val) i at hh
      rw [extendDysonWindowPath_of_mem hT _ t.property] at hh
      exact hh
    exact closure_minimal hSub hU (hD α)
  refine ⟨γ,hγ,F,hF,?_,hGap⟩
  let Y (α : J) := extendDysonWindowPath hT (F α)
  have hY (t : ℝ) : Continuous (fun α : J => Y α t) :=
    (continuous_eval_const (projIcc 0 T hT t)).comp hF.continuous
  have hSep (α : J) (t : ℝ) : StrictMono (Y α t) :=
    Fin.strictMono_iff_lt_succ.2 fun i => sub_pos.1 (hγ.trans_le (hGap α (projIcc 0 T hT t) i))
  have hInit : Continuous (fun α : J => dysonInterpolateInitial α.val x y) := by
    unfold dysonInterpolateInitial
    fun_prop
  have hStart (α : J) : Y α 0 = dysonInterpolateInitial α.val x y := by
    apply congr_fun (Continuous.ext_on hD (hY 0) hInit ?_) α
    intro β hβ
    have hZ₀ : extendDysonWindowPath hT (Z ⟨β,hβ⟩) 0 = dysonInterpolateInitial β.val x y := (hZ ⟨β,hβ⟩).1
    change extendDysonWindowPath hT (F β) 0 = _
    rw [hAgree ⟨β,hβ⟩]
    exact hZ₀
  intro α
  change Y α 0 = dysonInterpolateInitial α.val x y ∧ DysonPathOn T w (Y α)
  refine ⟨hStart α,⟨(continuous_extendDysonWindowPath hT (F α)).continuousOn,fun t _ => hSep α t,?_⟩⟩
  intro t ht i
  let A (α : J) := Y α t i
  let B (α : J) := Y α 0 i + w t i + ∫ v in (0:ℝ)..t, dysonRepulsion (Y α v) i
  have hA : Continuous A := (continuous_apply i).comp (hY t)
  have hIntegr : Continuous (fun α : J => ∫ v in (0:ℝ)..t, dysonRepulsion (Y α v) i) := by
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _ => γ⁻¹)
    · intro α
      exact (continuous_dysonRepulsion_coordinate (continuous_extendDysonWindowPath hT (F α))
        (hSep α) i).aestronglyMeasurable
    · intro α
      exact ae_of_all _ fun v _ => norm_dysonRepulsion_coordinate_le_of_adjacentGap
        hγ (fun j => hGap α (projIcc 0 T hT v) j) i
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun v _ => continuous_dysonRepulsion_coordinate (hY v) (fun α => hSep α v) i
  have hB : Continuous B := (((continuous_apply i).comp (hY 0)).add_const _).add hIntegr
  apply congr_fun (Continuous.ext_on hD hA hB ?_) α
  intro β hβ
  have hEq : F β = Z (⟨β,hβ⟩ : D) := hAgree ⟨β,hβ⟩
  have hPath : DysonPathOn T w (extendDysonWindowPath hT (Z ⟨β,hβ⟩)) := (hZ ⟨β,hβ⟩).2
  simpa only [A,B,Y,hEq] using hPath.integral_eq t ht i

end LevyProbe
