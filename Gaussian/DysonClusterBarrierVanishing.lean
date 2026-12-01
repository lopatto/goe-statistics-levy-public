module

public import Gaussian.DysonClusterLogSqrt
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith

/-! Any fixed positive localization vanishes under a decreasing logarithmic collision threshold. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- A bound for every small threshold, with numerator independent of that
threshold, forces the collision event to have zero outer measure. -/
theorem measure_eq_zero_of_dysonCluster_barrier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (H : Set Ω) {d c M C : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hBound : ∀ a ∈ Ioo 0 d, dysonClusterLogSqrt c a < M →
      P H ≤ ENNReal.ofReal (C/(M-dysonClusterLogSqrt c a))) : P H = 0 := by
  by_contra hH
  have hp : 0 < P.real H := ENNReal.toReal_pos hH (measure_ne_top P H)
  let ε := P.real H/2
  have hε : 0 < ε := half_pos hp
  let y := M-c*Real.sqrt d-C/ε-1
  let a := min (d/2) (Real.exp y)
  have ha : 0 < a := lt_min (half_pos hd) (Real.exp_pos _)
  have had : a < d := (min_le_left ..).trans_lt (half_lt_self hd)
  have hLog : Real.log a ≤ y := (Real.log_le_log ha (min_le_right ..)).trans_eq (Real.log_exp y)
  have hRoot : c*Real.sqrt a ≤ c*Real.sqrt d :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt had.le) hc
  have hGap : C/ε+1 ≤ M-dysonClusterLogSqrt c a := by
    unfold dysonClusterLogSqrt
    dsimp only [y] at hLog
    linarith only [hLog,hRoot]
  have hDiv : 0 ≤ C/ε := div_nonneg hC hε.le
  have hPos : 0 < M-dysonClusterLogSqrt c a := by linarith only [hGap,hDiv]
  have hSmall : C/(M-dysonClusterLogSqrt c a) ≤ ε := by
    apply (div_le_iff₀ hPos).mpr
    have h := (div_le_iff₀ hε).mp
      ((show C/ε ≤ C/ε+1 from le_add_of_nonneg_right zero_le_one).trans hGap)
    simpa only [mul_comm] using h
  have hb := (hBound a ⟨ha,had⟩ (sub_pos.mp hPos)).trans (ENNReal.ofReal_le_ofReal hSmall)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hε.le] at hReal
  change P.real H ≤ P.real H/2 at hReal
  linarith only [hReal,hp]

end LevyProbe
