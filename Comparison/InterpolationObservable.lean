module

public import Comparison.InterpolationDerivative
public import Reduction.Contracts
import Comparison.ResolventHeight
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The interpolation derivative of an entry test

Project the complex resolvent to the selected real coordinates. The ordinary
chain rule gives the derivative of a smooth test on this finite product.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `gvcompare`: the projected resolvent coordinates of the smooth test. -/
def greenCoordinates {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) : Fin m → ℝ :=
  fun a => let z := resolventEntry (interpolate p law γ xw) (i a) (j a) (u a) (height a)
    if proj a then z.im else z.re

/-- `psif`: the projected resolvent derivatives in the same coordinate order. -/
def greenCoordinateVelocities {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) : Fin m → ℝ :=
  fun a =>
    let z := resolventEntryVariation (interpolate p law γ xw) (interpolateVelocity p law γ xw)
      (i a) (j a) (u a) (height a)
    if proj a then z.im else z.re

/-- `psif`, `Proofm1`: the chain rule for a samplewise smooth observable. -/
theorem hasDerivAt_interpolatedObservable {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (xw : UpperEntries n × UpperEntries n) {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1)
    (hheight : ∀ a, 0 < height a) (F : (Fin m → ℝ) → ℝ)
    (hF : DifferentiableAt ℝ F (greenCoordinates p law u height proj i j γ xw)) :
    HasDerivAt (fun t => F (greenCoordinates p law u height proj i j t xw))
      (fderiv ℝ F (greenCoordinates p law u height proj i j γ xw)
        (greenCoordinateVelocities p law u height proj i j γ xw)) γ := by
  have hcoord : HasDerivAt (fun t => greenCoordinates p law u height proj i j t xw)
      (greenCoordinateVelocities p law u height proj i j γ xw) γ := by
    apply hasDerivAt_pi.2
    intro a
    have hres := hasDerivAt_resolventEntry_interpolate p law xw (i a) (j a) (u a) (hheight a) hγ
    cases ha : proj a
    · simpa only [greenCoordinates, greenCoordinateVelocities, ha, Bool.false_eq_true, ite_false, Function.comp_def, Complex.reCLM_apply]
        using Complex.reCLM.hasFDerivAt.comp_hasDerivAt γ hres
    · simpa only [greenCoordinates, greenCoordinateVelocities, ha, ite_true, Function.comp_def, Complex.imCLM_apply]
        using Complex.imCLM.hasFDerivAt.comp_hasDerivAt γ hres
  exact hF.hasFDerivAt.comp_hasDerivAt γ hcoord

/-- `psif`, `Proofm1`: evaluation of the derivative is the sum of coordinate
partial derivatives times their velocities. -/
theorem fderiv_apply_eq_sum_coordinateDerivative {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (x v : Fin m → ℝ) :
    fderiv ℝ F x v = ∑ a, coordinateDerivative F (fun _ : Fin 1 => a) x * v a := by
  have hsum : v = ∑ a, v a • Pi.single a (1 : ℝ) := by
    ext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      simp [hab]
    · simp
  conv_lhs => rw [hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [coordinateDerivative, iteratedFDeriv_one_apply, smul_eq_mul, mul_comm]

/-- `gvcompare`: measurability in the law variable at a fixed interpolation parameter. -/
theorem measurable_greenCoordinates {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (γ : ℝ) (hheight : ∀ a, 0 < height a) :
    Measurable (greenCoordinates p law u height proj i j γ) := by
  apply measurable_pi_iff.2
  intro a
  have hm := (continuous_resolventEntry (i a) (j a) (u a) (height a)
    (hheight a).ne').measurable.comp (measurable_interpolate p law n γ)
  cases ha : proj a
  · simpa only [greenCoordinates, ha, Bool.false_eq_true, ite_false, Function.comp_def] using Complex.continuous_re.measurable.comp hm
  · simpa only [greenCoordinates, ha, ite_true, Function.comp_def] using Complex.continuous_im.measurable.comp hm

end LevyProbe
