module

public import Gaussian.TruncatedCauchyFiniteGridSmoothing
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Ring

/-! The cutoff law depends on time and density only through their product. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Density is a linear change of clock in the cutoff law. -/
theorem truncatedCauchyLaw_eq_unitDensity (time density cutoff : ℝ≥0) :
    (truncatedCauchyLaw time density cutoff : Measure ℝ) = truncatedCauchyLaw (density*time) 1 cutoff := by
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_truncatedCauchyLaw,charFun_truncatedCauchyLaw,NNReal.coe_mul,NNReal.coe_one]
  congr 1
  unfold truncatedCauchySymbol
  push_cast
  ring

/-- The positive-time density and all spatial derivatives have the same
linear clock change; the equality here also holds for the total extension. -/
theorem truncatedCauchyLebesgueDensity_eq_unitDensity (time density cutoff : ℝ≥0) :
    truncatedCauchyLebesgueDensity time density cutoff = truncatedCauchyLebesgueDensity (density*time) 1 cutoff := by
  unfold truncatedCauchyLebesgueDensity
  rw [truncatedCauchyLaw_eq_unitDensity]

/-- The deterministic grid and normalized source weights are preserved
under the cutoff continuum clock change. -/
theorem truncatedCauchyGridSmoothing_eq_unitDensity {n : ℕ} (time density cutoff : ℝ≥0)
    (origin mesh : ℝ) (w : Fin n → ℝ) :
    truncatedCauchyGridSmoothing time density cutoff origin mesh w =
      truncatedCauchyGridSmoothing (density*time) 1 cutoff origin mesh w := by
  funext x
  unfold truncatedCauchyGridSmoothing truncatedCauchyFiniteSmoothing
  simp_rw [truncatedCauchyLebesgueDensity_eq_unitDensity time density cutoff]

end LevyProbe
