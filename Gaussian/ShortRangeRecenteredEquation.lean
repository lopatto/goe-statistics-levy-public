module

public import Gaussian.ShortRangeCappedPositionBound
public import Gaussian.DysonWindowCenteredMasked
import Mathlib.Tactic.Abel

/-! Integrated and recentered equations for the actual shortened path. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Along a collision-free shortened path, the genuine reciprocal interactions and the
external force form a continuous additive drift. Subtracting an absolutely continuous
common center leaves the driving increments unchanged and subtracts its velocity. -/
theorem AdditiveDriftWindowSolves.shortRange_recentered_sub_eq_integral
    {n : ℕ} {T : ℝ} {hT : 0 ≤ T} (J : Fin n → Finset (Fin n)) (N : ℝ)
    {z : Fin n → ℝ} {W F X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) z
      (W+dysonWindowSignalPrimitive hT F) X)
    (hSimple : ∀ t, Function.Injective (X t))
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (center velocity : ℝ → ℝ) (hV : Continuous velocity)
    (hCenter : center b-center a = ∫ s in a..b, velocity s) (i : Fin n) :
    let x (s : ℝ) (j : Fin n) := extendDysonWindowPath hT X s j-center s
    x b i-x a i = (extendDysonWindowPath hT W b i-extendDysonWindowPath hT W a i) +
      ∫ s in a..b, shortRangeMaskedDysonRepulsion J N (x s) i+extendDysonWindowPath hT F s i-velocity s := by
  intro x
  let D := shortRangeMaskedRepulsionPath J N X
  let W' := W+dysonWindowSignalPrimitive hT D
  have hD (s : ℝ) : extendDysonWindowPath hT D s =
      shortRangeMaskedDysonRepulsion J N (extendDysonWindowPath hT X s) :=
    shortRangeMaskedRepulsionPath_eval_of_simple J N hSimple (projIcc 0 T hT s)
  have hH : AdditiveDriftWindowSolves hT (fun _ : Fin n → ℝ => 0) z
      (W'+dysonWindowSignalPrimitive hT F) X := by
    intro t
    rw [intervalIntegral.integral_zero, add_zero, hX t]
    have hInt : (∫ s in (0:ℝ)..t.val,
        shortRangeMaskedDysonRepulsion J N (extendDysonWindowPath hT X s)) =
        dysonWindowSignalPrimitive hT D t := by
      change _ = ∫ s in (0:ℝ)..t.val, extendDysonWindowPath hT D s
      exact intervalIntegral.integral_congr fun s _ => (hD s).symm
    rw [hInt]
    simp only [W', ContinuousMap.add_apply,dysonWindowSignalPrimitive_zero]
    abel
  have hEq := hH.sub_eq_forced_integral continuous_const ha hb i
  have hPrimitive : extendDysonWindowPath hT (dysonWindowSignalPrimitive hT D) b i-
      extendDysonWindowPath hT (dysonWindowSignalPrimitive hT D) a i =
      ∫ s in a..b, extendDysonWindowPath hT D s i := by
    have hZero : AdditiveDriftWindowSolves hT (fun _ : Fin n → ℝ => 0) 0
        (0+dysonWindowSignalPrimitive hT D) (dysonWindowSignalPrimitive hT D) := by
      intro t
      simp [dysonWindowSignalPrimitive_zero]
    simpa [extendDysonWindowPath] using hZero.sub_eq_forced_integral continuous_const ha hb i
  have hDrift (s : ℝ) : shortRangeMaskedDysonRepulsion J N (x s) = extendDysonWindowPath hT D s := by
    rw [hD]
    exact shortRangeMaskedDysonRepulsion_add_common J N _ (-center s)
  simp only [x, hDrift]
  have hDC : Continuous (fun s : ℝ => extendDysonWindowPath hT D s i) :=
    (continuous_apply i).comp (continuous_extendDysonWindowPath hT D)
  have hFC : Continuous (fun s : ℝ => extendDysonWindowPath hT F s i) :=
    (continuous_apply i).comp (continuous_extendDysonWindowPath hT F)
  have hSubtract : (∫ s in a..b, extendDysonWindowPath hT D s i+extendDysonWindowPath hT F s i-velocity s) =
      (∫ s in a..b, extendDysonWindowPath hT D s i+extendDysonWindowPath hT F s i) - ∫ s in a..b, velocity s := by
    simpa only [Pi.add_apply] using intervalIntegral.integral_sub
      ((hDC.add hFC).intervalIntegrable (μ := volume) a b) (hV.intervalIntegrable (μ := volume) a b)
  rw [hSubtract,intervalIntegral.integral_add (hDC.intervalIntegrable a b) (hFC.intervalIntegrable a b),
    ← hCenter,← hPrimitive]
  simp only [Pi.zero_apply,zero_add] at hEq
  change _ = (extendDysonWindowPath hT W b i+
      extendDysonWindowPath hT (dysonWindowSignalPrimitive hT D) b i-
    (extendDysonWindowPath hT W a i+extendDysonWindowPath hT (dysonWindowSignalPrimitive hT D) a i)) + _ at hEq
  linarith only [hEq]

end LevyProbe
