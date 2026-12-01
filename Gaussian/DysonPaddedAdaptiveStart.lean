module

public import Gaussian.DysonRankPadding
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Measurable distant ghost starts that are ordered on the full carrier. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The fixed ghost positions of LSY v4 are kept whenever the native
start is within the prescribed far barrier. Outside it the ghosts move
farther away so the ordering stays valid on the entire carrier. -/
def dysonPaddedAdaptiveOuter {n : ℕ} (outer : ℝ) (x : Fin (n+1) → ℝ) : ℝ :=
  max outer (‖x‖+1)

theorem dysonPaddedAdaptiveOuter_eq {n : ℕ} {outer : ℝ} {x : Fin (n+1) → ℝ}
    (hx : ‖x‖+1 ≤ outer) : dysonPaddedAdaptiveOuter outer x = outer :=
  max_eq_left hx

theorem continuous_dysonPaddedStart {n : ℕ} (center : Fin (n+1)) (gap : ℝ) :
    Continuous (fun p : ℝ × (Fin (n+1) → ℝ) => dysonPaddedStart center p.1 gap p.2) := by
  apply continuous_pi
  intro j
  unfold dysonPaddedStart
  split_ifs
  · exact (continuous_fst.neg).sub continuous_const
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_fst.add continuous_const

theorem continuous_dysonPaddedAdaptiveStart {n : ℕ} (center : Fin (n+1)) (outer gap : ℝ) :
    Continuous (fun x : Fin (n+1) → ℝ =>
      dysonPaddedStart center (dysonPaddedAdaptiveOuter outer x) gap x) := by
  have hNorm : Continuous (fun x : Fin (n+1) → ℝ => ‖x‖) := continuous_norm
  exact (continuous_dysonPaddedStart center gap).comp
    ((continuous_const.max (hNorm.add_const 1)).prodMk continuous_id)

/-- No truncation or conditioning of the native law is required to ensure
that the padded random start is simple. -/
theorem strictMono_dysonPaddedAdaptiveStart {n : ℕ} (center : Fin (n+1)) (outer : ℝ)
    {gap : ℝ} (hGap : 0 < gap) {x : Fin (n+1) → ℝ} (hx : StrictMono x) :
    StrictMono (dysonPaddedStart center (dysonPaddedAdaptiveOuter outer x) gap x) := by
  have hOuter : ‖x‖+1 ≤ dysonPaddedAdaptiveOuter outer x := le_max_right _ _
  have hPos : 0 < dysonPaddedAdaptiveOuter outer x :=
    (by positivity : 0 < ‖x‖+1).trans_le hOuter
  refine strictMono_dysonPaddedStart center hPos hGap hx fun i => ?_
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans_lt ((lt_add_of_pos_right _ zero_lt_one).trans_le hOuter)

end LevyProbe
