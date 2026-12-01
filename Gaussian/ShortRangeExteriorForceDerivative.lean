module

public import Gaussian.ShortRangeReciprocalPathDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The exterior force and its label derivative in the shortened Dyson equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Translation by a common scalar does not change any masked reciprocal interaction. -/
theorem shortRangeMaskedDysonRepulsion_add_common {n : ℕ} (J : Fin n → Finset (Fin n)) (N : ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    shortRangeMaskedDysonRepulsion J N (fun i => x i+c) = shortRangeMaskedDysonRepulsion J N x := by
  funext i
  unfold shortRangeMaskedDysonRepulsion
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

/-- The exterior drift in LSY (3.46). It is zero on the interior set. In the exterior it is
the original path's omitted reciprocal force plus the scalar centering rate. -/
def shortRangeExteriorForcePath {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n))
    (N : ℝ) (Z : DysonWindowPath n T) (centerRate : C(Icc (0:ℝ) T,ℝ)) : DysonWindowPath n T :=
  dysonWindowPack n T fun i => if i ∈ ext then
    dysonWindowCoordinate i (shortRangeMaskedRepulsionPath (fun i => Finset.univ \ J i) N Z) + centerRate else 0

theorem shortRangeExteriorForcePath_eval_of_simple {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n))
    (ext : Finset (Fin n)) (N : ℝ) {Z : DysonWindowPath n T}
    (hSimple : ∀ t, Function.Injective (Z t)) (centerRate : C(Icc (0:ℝ) T,ℝ))
    (t : Icc (0:ℝ) T) (i : Fin n) :
    shortRangeExteriorForcePath J ext N Z centerRate t i =
      if i ∈ ext then (N⁻¹ * ∑ j ∈ Finset.univ \ J i, (Z t i-Z t j)⁻¹) + centerRate t else 0 := by
  let K (j : Fin n) := Finset.univ \ J j
  let M := shortRangeMaskedRepulsionPath K N Z
  have hM := congrFun (shortRangeMaskedRepulsionPath_eval_of_simple K N hSimple t) i
  change (if i ∈ ext then dysonWindowCoordinate i M + centerRate else 0) t =
    if i ∈ ext then shortRangeMaskedDysonRepulsion K N (Z t) i + centerRate t else 0
  by_cases hi : i ∈ ext
  · rw [ite_eq_left hi,ite_eq_left hi]
    change M t i + centerRate t = _
    rw [hM]
  · simp only [ite_eq_right hi,ContinuousMap.zero_apply]

/-- LSY (3.65): the exterior force derivative is the omitted-edge reciprocal-square
generator of the full path applied to its label derivative, plus the centering-rate
derivative. Scalar centering need not be differentiated inside a gap. -/
theorem exists_shortRangeExteriorForcePath_derivative {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ)
    {Z : ℝ → DysonWindowPath n T} {D : DysonWindowPath n T}
    {center : ℝ → C(Icc (0:ℝ) T,ℝ)} {m : C(Icc (0:ℝ) T,ℝ)}
    {L : Set ℝ} {α : ℝ} (hZ : HasDerivWithinAt Z D L α)
    (hCenter : HasDerivWithinAt center m L α) (hSimple : ∀ t, Function.Injective (Z α t)) :
    ∃ F : DysonWindowPath n T,
      HasDerivWithinAt (fun β => shortRangeExteriorForcePath J ext N (Z β) (center β)) F L α ∧
      ∀ t i, F t i = if i ∈ ext then
        shortRangeGenerator (shortRangeMaskedComparisonRate (fun i => Finset.univ \ J i) N
          (Z α t) (Z α t)) (D t) i + m t else 0 := by
  let K (i : Fin n) := Finset.univ \ J i
  obtain ⟨E,hE,hFormula⟩ := exists_shortRangeMaskedRepulsionPath_derivative K N hZ hSimple
  let V (i : Fin n) := if i ∈ ext then dysonWindowCoordinate i E + m else 0
  let W := dysonWindowPack n T V
  have h (i : Fin n) : HasDerivWithinAt (fun β => if i ∈ ext then
      dysonWindowCoordinate i (shortRangeMaskedRepulsionPath K N (Z β)) + center β else 0)
      (V i) L α := by
    by_cases hi : i ∈ ext
    · simp only [V,ite_eq_left hi]
      exact ((dysonWindowCoordinate i).hasFDerivAt.comp_hasDerivWithinAt α hE).add hCenter
    · simp only [V,ite_eq_right hi]
      exact hasDerivWithinAt_const α L 0
  have hW := (dysonWindowPack n T).hasFDerivAt.comp_hasDerivWithinAt α (hasDerivWithinAt_pi.2 h)
  refine ⟨W,hW,?_⟩
  intro t i
  change V i t = _
  by_cases hi : i ∈ ext
  · simp only [V,ite_eq_left hi,ContinuousMap.add_apply]
    change E t i + m t = _
    rw [hFormula]
  · simp only [V,ite_eq_right hi,ContinuousMap.zero_apply]

end LevyProbe
