module

public import Gaussian.DysonWindowIntegrableRestart
import Mathlib.Topology.Order.ProjIcc

/-! Localizing the forcing and initial norm on a restarted compact window. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- Clamp each coordinate to the same closed interval. -/
def dysonRestartClamp {n : ℕ} {M : ℝ} (hM : 0 ≤ M) : C((Fin n → ℝ), (Fin n → ℝ)) :=
  ⟨fun x i => (projIcc (-M) M (neg_le_self hM) (x i)).val,
    continuous_pi fun i => continuous_subtype_val.comp
      ((continuous_projIcc (h:=neg_le_self hM)).comp (continuous_apply i))⟩

theorem abs_dysonRestartClamp_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (x : Fin n → ℝ) (i : Fin n) : |dysonRestartClamp hM x i| ≤ M := by
  change |(projIcc (-M) M (neg_le_self hM) (x i)).val| ≤ M
  exact abs_le.mpr (projIcc (-M) M (neg_le_self hM) (x i)).property

theorem dysonRestartClamp_eq {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ M) : dysonRestartClamp hM x = x := by
  funext i
  change (projIcc (-M) M (neg_le_self hM) (x i)).val = x i
  exact congrArg Subtype.val (projIcc_of_mem _ (abs_le.mp (hx i)))

/-- Clip the force without changing any value on a prefix where it already satisfies the cap. -/
def dysonWindowClippedForce {n : ℕ} {T M : ℝ} (hM : 0 ≤ M) (B : DysonWindowPath n T) :
    DysonWindowPath n T := (dysonRestartClamp hM).comp B

theorem continuous_dysonWindowClippedForce {n : ℕ} {T M : ℝ} (hM : 0 ≤ M) :
    Continuous (dysonWindowClippedForce (n:=n) (T:=T) hM) := (dysonRestartClamp hM).continuous_postcomp

theorem abs_dysonWindowClippedForce_le {n : ℕ} {T M : ℝ} (hM : 0 ≤ M)
    (B : DysonWindowPath n T) (t : Icc 0 T) (i : Fin n) : |dysonWindowClippedForce hM B t i| ≤ M :=
  abs_dysonRestartClamp_le hM (B t) i

theorem restrict_dysonWindowClippedForce {n : ℕ} {U T M : ℝ} (hM : 0 ≤ M) (hUT : U ≤ T)
    (B : DysonWindowPath n T) : restrictDysonWindowPath hUT (dysonWindowClippedForce hM B) =
      dysonWindowClippedForce hM (restrictDysonWindowPath hUT B) := by
  ext t i
  rfl

/-- A restarted capped solution coincides with its force-clipped version while the original
force is within the clipping interval. -/
theorem AdditiveDriftWindowSolves.restrict_eq_clippedForce {n : ℕ} {U T M : ℝ}
    (hU : 0 ≤ U) (hUT : U ≤ T) (hM : 0 ≤ M)
    {R : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0} (hR : LipschitzWith K R)
    {z : Fin n → ℝ} {W B X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves (hU.trans hUT) R z
      (W+dysonWindowSignalPrimitive (hU.trans hUT) B) X)
    (hY : AdditiveDriftWindowSolves (hU.trans hUT) R z
      (W+dysonWindowSignalPrimitive (hU.trans hUT) (dysonWindowClippedForce hM B)) Y)
    (hForce : ∀ t : Icc (0:ℝ) U, ∀ i, |B ⟨t.val,t.property.1,t.property.2.trans hUT⟩ i| ≤ M) :
    restrictDysonWindowPath hUT X = restrictDysonWindowPath hUT Y := by
  apply hX.restrict_eq_of_force_agrees hU hUT hR hY
  apply ContinuousMap.ext
  intro t
  exact (dysonRestartClamp_eq hM (hForce t)).symm

end LevyProbe
