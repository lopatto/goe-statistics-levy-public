module

public import Gaussian.DysonPaddedWindowClock

/-! The usual Dyson solution graph in the additive-drift path formulation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The native graph uses exactly the native count normalization.
This converts its continuous integral equation into the path formulation
used by the padding stability estimate. -/
theorem dysonWindowSolutionGraph_solves_native {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {d : Fin n → ℝ} {B X : DysonWindowPath n T}
    (hGraph : ((d,B),X) ∈ dysonWindowSolutionGraph n hT) :
    AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion (n:ℝ)) d B X ∧
      ∀ t, StrictMono (X t) := by
  let x := extendDysonWindowPath hT X
  let b := extendDysonWindowPath hT B
  have hSol : x 0 = d ∧ DysonPathOn T b x := hGraph
  have hStrict (t : Icc (0:ℝ) T) : StrictMono (X t) := by
    have h := hSol.2.strictMono t.val t.property
    rwa [show x t.val = X t from extendDysonWindowPath_of_mem hT X t.property] at h
  have hB₀ : B ⟨0,left_mem_Icc.2 hT⟩ = 0 := by
    funext i
    have h := hSol.2.integral_eq 0 (left_mem_Icc.2 hT) i
    rw [intervalIntegral.integral_same,add_zero] at h
    have h0 : b 0 i = 0 := by linarith only [h]
    exact congrArg (fun y : Fin n → ℝ => y i)
      (extendDysonWindowPath_of_mem hT B (left_mem_Icc.2 hT)).symm |>.trans h0
  refine ⟨?_,hStrict⟩
  intro t
  let J (_ : Fin n) : Finset (Fin n) := Finset.univ
  let F := shortRangeMaskedRepulsionPath J (n:ℝ) X
  have hForce (u : ℝ) : dysonNativeNormalizedRepulsion (n:ℝ) (x u) =
      extendDysonWindowPath hT F u :=
    (shortRangeMaskedDysonRepulsion_full_eq_native (n:ℝ) _).symm.trans
      ((shortRangeMaskedRepulsionPath_eval_of_simple J (n:ℝ) (fun t => (hStrict t).injective)
        (projIcc 0 T hT u)).symm)
  have hInt : IntervalIntegrable (fun u => dysonNativeNormalizedRepulsion (n:ℝ) (x u)) volume 0 t.val := by
    simp_rw [hForce]
    exact (continuous_extendDysonWindowPath hT F).intervalIntegrable _ _
  funext i
  have hProj : (∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion (n:ℝ) (x v)) i =
      ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion (n:ℝ) (x v) i :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hInt).symm
  have h := hSol.2.integral_eq t.val t.property i
  change x t.val i = x 0 i+b t.val i+_ at h
  rw [show x t.val = X t from extendDysonWindowPath_of_mem hT X t.property,
    show b t.val = B t from extendDysonWindowPath_of_mem hT B t.property,hSol.1] at h
  change X t i = (d + (B t-B ⟨0,left_mem_Icc.2 hT⟩)+
    ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion (n:ℝ) (x v)) i
  rw [hB₀,sub_zero,Pi.add_apply,Pi.add_apply,hProj]
  exact h

end LevyProbe
