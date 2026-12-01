module

public import Gaussian.ShortRangeExteriorForceDerivative
public import Gaussian.DysonSolutionPrefix
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Normed.Ring.Units

/-! The exterior force is a measurable function of the full-path prefix and centering-rate prefix. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators

namespace LevyProbe

private theorem measurable_dysonWindowScalarInverse (T : ℝ) :
    Measurable (Ring.inverse : C(Icc (0:ℝ) T,ℝ) → C(Icc (0:ℝ) T,ℝ)) := by
  classical
  let E := C(Icc (0:ℝ) T,ℝ)
  let A : Set E := {x | IsUnit x}
  have hA : IsOpen A := Units.isOpen
  have hInv : ContinuousOn (Ring.inverse : E → E) A := by
    rintro _ ⟨u,rfl⟩
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hm := hInv.measurable_piecewise (continuousOn_const : ContinuousOn (fun _ : E => (0:E)) Aᶜ)
    hA.measurableSet
  have hEq : (Ring.inverse : E → E) = A.piecewise Ring.inverse (fun _ => 0) := by
    funext x
    by_cases h : x ∈ A
    · rw [piecewise_eq_of_mem A _ _ h]
    · rw [piecewise_eq_of_notMem A _ _ h, Ring.inverse_non_unit _ h]
  rw [hEq]
  exact hm

private theorem measurable_dysonWindowGapReciprocal {n : ℕ} {T : ℝ} (i j : Fin n) :
    Measurable (fun X : DysonWindowPath n T => dysonWindowGapReciprocal X i j) := by
  by_cases h : i=j
  · simp only [dysonWindowGapReciprocal,ite_eq_left h]
    exact measurable_const
  · simp only [dysonWindowGapReciprocal,ite_eq_right h]
    exact (measurable_dysonWindowScalarInverse T).comp
      ((dysonWindowCoordinate i).continuous.measurable.sub (dysonWindowCoordinate j).continuous.measurable)

theorem measurable_shortRangeMaskedRepulsionPath {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n)) (N : ℝ) :
    Measurable (shortRangeMaskedRepulsionPath (T:=T) J N) := by
  apply (dysonWindowPack n T).continuous.measurable.comp
  apply Measurable.of_eval
  intro i
  have hSum : Measurable (fun X : DysonWindowPath n T => ∑ j ∈ J i, dysonWindowGapReciprocal X i j) :=
    Finset.measurable_sum _ fun j _ => measurable_dysonWindowGapReciprocal i j
  have hScale : Measurable (fun U : C(Icc (0:ℝ) T,ℝ) => N⁻¹ • U) := by fun_prop
  exact hScale.comp hSum

/-- The exterior force is Borel jointly in the original full path and the scalar centering rate. -/
theorem measurable_shortRangeExteriorForcePath {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n))
    (ext : Finset (Fin n)) (N : ℝ) :
    Measurable (fun p : DysonWindowPath n T × C(Icc (0:ℝ) T,ℝ) =>
      shortRangeExteriorForcePath J ext N p.1 p.2) := by
  apply (dysonWindowPack n T).continuous.measurable.comp
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ ext
  · simp only [ite_eq_left hi]
    exact (((dysonWindowCoordinate i).continuous.measurable.comp
      (measurable_shortRangeMaskedRepulsionPath (fun i => Finset.univ \ J i) N)).comp measurable_fst).add
      measurable_snd
  · simp only [ite_eq_right hi]
    exact measurable_const

/-- Restrict a scalar continuous path to a shorter initial interval. -/
def restrictDysonWindowScalarPath {U T : ℝ} (hUT : U ≤ T) (C : C(Icc (0:ℝ) T,ℝ)) :
    C(Icc (0:ℝ) U,ℝ) :=
  ⟨fun t => C ⟨t.val,t.property.1,t.property.2.trans hUT⟩,
    C.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem measurable_restrictDysonWindowScalarPath {U T : ℝ} (hUT : U ≤ T) :
    Measurable (restrictDysonWindowScalarPath hUT) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact ContinuousMap.measurable_eval (⟨t.val,t.property.1,t.property.2.trans hUT⟩ : Icc (0:ℝ) T)

/-- On a collision-free full path, the force observed before any time uses only the original
path and scalar centering rate observed before that time. -/
theorem restrict_shortRangeExteriorForcePath {n : ℕ} {U T : ℝ} (hUT : U ≤ T)
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ)
    {Z : DysonWindowPath n T} (hZ : ∀ t, Function.Injective (Z t))
    (m : C(Icc (0:ℝ) T,ℝ)) :
    restrictDysonWindowPath hUT (shortRangeExteriorForcePath J ext N Z m) =
      shortRangeExteriorForcePath J ext N (restrictDysonWindowPath hUT Z) (restrictDysonWindowScalarPath hUT m) := by
  apply ContinuousMap.ext
  intro t
  funext i
  let u : Icc (0:ℝ) T := ⟨t.val,t.property.1,t.property.2.trans hUT⟩
  have hP (v : Icc (0:ℝ) U) : Function.Injective (restrictDysonWindowPath hUT Z v) :=
    hZ ⟨v.val,v.property.1,v.property.2.trans hUT⟩
  change shortRangeExteriorForcePath J ext N Z m u i =
    shortRangeExteriorForcePath J ext N (restrictDysonWindowPath hUT Z) (restrictDysonWindowScalarPath hUT m) t i
  rw [shortRangeExteriorForcePath_eval_of_simple J ext N hZ m u i,
    shortRangeExteriorForcePath_eval_of_simple J ext N hP (restrictDysonWindowScalarPath hUT m) t i]
  rfl

end LevyProbe
