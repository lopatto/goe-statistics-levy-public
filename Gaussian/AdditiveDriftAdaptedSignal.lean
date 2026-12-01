module

public import Gaussian.AdditiveDriftWindowMap
public import Mathlib.Probability.Process.Filtration

/-! A capped equation driven by the whole integrated adapted signal is adapted. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace LevyProbe

/-- The original capped solution with an integrated force inherits the adapted prefix of
the additive signal, even when the derivative of the forcing is only locally continuous. -/
theorem AdditiveDriftWindowSolves.measurable_prefix_of_adapted_signal {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ} {T : ℝ≥0}
    {R : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ≥0} (hR : LipschitzWith K R) (hL : ∀ x, ‖R x‖ ≤ L)
    (z : Ω → Fin n → ℝ) (C X : Ω → DysonWindowPath n T)
    (hX : ∀ w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) R (z w) (C w) (X w))
    (hz : Measurable[ℱ 0] z)
    (hC : ∀ (t : ℝ≥0) (ht : t ≤ T), Measurable[ℱ t] (fun w =>
      restrictDysonWindowPath (show (t:ℝ) ≤ T by exact_mod_cast ht) (C w)))
    (r : ℝ≥0) (hr : r ≤ T) : Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w)) := by
  let h : (r:ℝ) ≤ T := NNReal.coe_le_coe.mpr hr
  obtain ⟨F,hF,hAgree⟩ := exists_measurable_additiveDriftWindowSolution_of_prefix (NNReal.coe_nonneg r) hR hL
  have hz' : Measurable[ℱ r] z := hz.mono (ℱ.mono zero_le) le_rfl
  have hM := hF.comp (hz'.prodMk (hC r hr))
  have hEq : (fun w => restrictDysonWindowPath h (X w)) =
      fun w => F (z w,restrictDysonWindowPath h (C w)) := funext fun w => hAgree h (hX w)
  rw [show (fun w => restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w)) = _ from hEq]
  exact hM

end LevyProbe
