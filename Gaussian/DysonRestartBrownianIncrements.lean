module

public import Gaussian.DysonRestartAdaptedPrefix
import Mathlib.Tactic.Ring

/-! The translated noise increments have the exact shifted Brownian formula. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- The drift equation on a restarted time window uses the original coordinate noise minus
its value at the restart time, with the original variance. -/
theorem ae_extend_translateDysonWindowPath_sub_eq_brownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {q T : ℝ≥0} (hqT : q ≤ T) {W : Ω → DysonWindowPath n T}
    {B : Fin n → ℝ≥0 → Ω → ℝ} {σ : ℝ}
    (hW : ∀ (r : ℝ≥0), r ≤ T → ∀ i, ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) r i = σ*B i r w)
    (a b : ℝ≥0) (hab : a ≤ b) (hb : (b:ℝ) ≤ (T:ℝ)-(q:ℝ)) (i : Fin n) :
    let hq := NNReal.coe_nonneg q
    let h := (show (q:ℝ) ≤ (T:ℝ) by exact_mod_cast hqT)
    let U := (T:ℝ)-(q:ℝ)
    let Y (w : Ω) := translateDysonWindowPath hq h (W w)
    ∀ᵐ w ∂P, extendDysonWindowPath (sub_nonneg.mpr h : 0 ≤ U) (Y w) b i-
      extendDysonWindowPath (sub_nonneg.mpr h : 0 ≤ U) (Y w) a i =
      σ*((B i (q+b) w-B i q w)-(B i (q+a) w-B i q w)) := by
  intro hq h U Y
  have ha : (a:ℝ) ≤ U := (show (a:ℝ) ≤ (b:ℝ) by exact_mod_cast hab).trans hb
  have hA : q+a ≤ T := by exact_mod_cast (show (q:ℝ)+(a:ℝ) ≤ T by linarith only [ha])
  have hB : q+b ≤ T := by exact_mod_cast (show (q:ℝ)+(b:ℝ) ≤ T by linarith only [hb])
  filter_upwards [hW (q+a) hA i,hW (q+b) hB i] with w hWa hWb
  change extendDysonWindowPath _ (translateDysonWindowPath hq h (W w)) b i-
      extendDysonWindowPath _ (translateDysonWindowPath hq h (W w)) a i = _
  rw [extend_translateDysonWindowPath_of_mem hq h (W w) ⟨NNReal.coe_nonneg b,hb⟩,
    extend_translateDysonWindowPath_of_mem hq h (W w) ⟨NNReal.coe_nonneg a,ha⟩]
  rw [add_comm (b:ℝ) (q:ℝ),add_comm (a:ℝ) (q:ℝ)]
  change extendDysonWindowPath (NNReal.coe_nonneg T) (W w) (q+b:ℝ≥0) i-
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) (q+a:ℝ≥0) i = _
  rw [hWa,hWb]
  ring

end LevyProbe
