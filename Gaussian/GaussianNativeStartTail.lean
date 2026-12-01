module

public import Gaussian.GaussianNativeInitialSupport
public import Gaussian.GOEConditioning

/-! Exact native initial spectrum support at positive smoothing time. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A unit variance-time deformation of an arbitrary deterministic
matrix has a uniform initial spectral-position tail above an explicit
polynomial budget. -/
theorem measureReal_gaussianFrom_ascending_norm_excess_le {n : ℕ} (hn : 2 ≤ n)
    (x : UpperEntries n) {s u : ℝ} (hs : s ≤ 1) (hu : 0 ≤ u) :
    (gaussianFrom x s).real {p | (n:ℝ)*(‖x‖+u) < ‖ascendingGOEEigenvalue p‖} ≤
      2*(n:ℝ)^2*Real.exp (-(u^2/2)) := by
  let b := (n:ℝ)*(‖x‖+u)
  let A : Set (UpperEntries n) := {p | b < ‖ascendingGOEEigenvalue p‖}
  let F (w : UpperEntries n) := x+Real.sqrt s • w
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_ascendingGOEEigenvalues n).norm.measurable
  have hF : Measurable F := by unfold F; fun_prop
  have hIncl : F ⁻¹' A ⊆ {w : UpperEntries n | u < ‖w‖} := by
    intro w hw
    change b < ‖ascendingGOEEigenvalue (F w)‖ at hw
    by_contra hb
    have hb' : ‖w‖ ≤ u := le_of_not_gt hb
    have hS : Real.sqrt s ≤ 1 := (Real.sqrt_le_iff).2 (by norm_num; exact hs)
    have hNorm : ‖F w‖ ≤ ‖x‖+u := calc
      _ ≤ ‖x‖+‖Real.sqrt s • w‖ := norm_add_le _ _
      _ = ‖x‖+Real.sqrt s*‖w‖ := by rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ _ := add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hS).trans hb')
    exact (not_lt_of_ge ((norm_ascendingGOEEigenvalue_le_card_mul_norm (F w)).trans
      (mul_le_mul_of_nonneg_left hNorm (Nat.cast_nonneg n)))) hw
  change ((goe n).map F).real A ≤ _
  rw [Measure.real,Measure.map_apply hF hA,← Measure.real]
  exact (measureReal_mono hIncl).trans (measureReal_goe_norm_excess_le hn hu)

/-- The same support estimate for the native GOE start, with no artificial
deformation or conditioning. -/
theorem measureReal_goe_ascending_norm_excess_le {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    (goe n).real {p | (n:ℝ)*u < ‖ascendingGOEEigenvalue p‖} ≤
      2*(n:ℝ)^2*Real.exp (-(u^2/2)) := by
  have hZero : gaussianFrom (0 : UpperEntries n) 1 = goe n := by
    change (goe n).map (fun x : UpperEntries n => 0+Real.sqrt 1 • x) = goe n
    simp
  simpa only [hZero,norm_zero,zero_add] using measureReal_gaussianFrom_ascending_norm_excess_le hn
    (0:UpperEntries n) (show (1:ℝ) ≤ 1 from le_rfl) hu

end LevyProbe
