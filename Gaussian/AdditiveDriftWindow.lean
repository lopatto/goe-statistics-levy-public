module

public import Gaussian.DysonSolutionPathSpace
import Mathlib.Analysis.ODE.PicardLindelof

/-! Global compact-window existence with an arbitrary bounded Lipschitz drift and continuous input. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Interval NNReal

namespace LevyProbe

/-- The solution of a finite-dimensional additive-signal equation with drift `R`.
Subtracting the initial signal value makes the initial state exactly `z`. -/
def AdditiveDriftWindowSolves {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : (Fin n → ℝ) → Fin n → ℝ) (z : Fin n → ℝ) (C X : DysonWindowPath n T) : Prop :=
  ∀ t : Icc (0:ℝ) T, X t = z + (C t-C ⟨0,left_mem_Icc.2 hT⟩) +
    ∫ v in (0:ℝ)..t.val, R (extendDysonWindowPath hT X v)

theorem AdditiveDriftWindowSolves.initial {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : (Fin n → ℝ) → Fin n → ℝ} {z : Fin n → ℝ} {C X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT R z C X) :
    X ⟨0,left_mem_Icc.2 hT⟩ = z := by
  simpa only [sub_self,add_zero,intervalIntegral.integral_same] using hX ⟨0,left_mem_Icc.2 hT⟩

/-- A bounded globally Lipschitz drift has a solution on every compact interval, with
no size restriction on the continuous signal or initial state. A continuous external
forcing can be included in the signal before applying this theorem. -/
theorem exists_additiveDriftWindowSolves {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0} (hR : LipschitzWith K R)
    (hL : ∀ x, ‖R x‖ ≤ L) (z : Fin n → ℝ) (C : DysonWindowPath n T) :
    ∃ X : DysonWindowPath n T, AdditiveDriftWindowSolves hT R z C X := by
  let J := Icc (0:ℝ) T
  let t₀ : J := ⟨0,left_mem_Icc.2 hT⟩
  let S (u : ℝ) := extendDysonWindowPath hT C u - C t₀
  let f (u : ℝ) (y : Fin n → ℝ) := R (y + S u)
  let a : ℝ≥0 := L * ⟨T,hT⟩
  have hS : Continuous S := (continuous_extendDysonWindowPath hT C).sub continuous_const
  have hPL : IsPicardLindelof f t₀ z a 0 L K := by
    refine ⟨?_,?_,fun u _ y _ => hL (y+S u),?_⟩
    · intro u _
      have h : LipschitzWith K (f u) := by
        simpa only [mul_one,Function.comp_def] using hR.comp (isometry_add_right (S u)).lipschitz
      exact h.lipschitzOnWith
    · intro y _
      exact (hR.continuous.comp (continuous_const.add hS)).continuousOn
    · change (L:ℝ) * max (T-0) (0-0) ≤ (L:ℝ)*T - 0
      rw [sub_self,sub_zero,sub_zero,max_eq_left hT]
  have hz : z ∈ closedBall z (0:ℝ) := mem_closedBall_self le_rfl
  obtain ⟨Y,hY⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hz
  have hFixed := (ODE.FunSpace.isFixedPt_next_iff hPL hz).1 hY
  let X : DysonWindowPath n T :=
    ⟨fun t => Y.compProj t.val + (C t-C t₀),
      (Y.continuous_compProj.comp continuous_subtype_val).add (C.continuous.sub continuous_const)⟩
  refine ⟨X,?_⟩
  intro t
  have hEq : Y.compProj t.val = z + ∫ v in (0:ℝ)..t.val, f v (Y.compProj v) := by
    rw [ODE.FunSpace.compProj_of_mem t.property]
    exact hFixed t
  have hInt : (∫ v in (0:ℝ)..t.val, f v (Y.compProj v)) =
      ∫ v in (0:ℝ)..t.val, R (extendDysonWindowPath hT X v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le t.property.1] at hv
    have hv' : v ∈ Icc 0 T := ⟨hv.1,hv.2.trans t.property.2⟩
    change R (Y.compProj v+(extendDysonWindowPath hT C v-C t₀)) = R (extendDysonWindowPath hT X v)
    rw [extendDysonWindowPath_of_mem hT C hv',extendDysonWindowPath_of_mem hT X hv']
    rfl
  change Y.compProj t.val + (C t-C t₀) = _
  rw [hEq,hInt]
  abel

end LevyProbe
