module

public import Gaussian.FreeQuantileAffine
public import Gaussian.NativeInitialRankBracketing

/-! Positive affine transport of the parity-corrected classical rank. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `universalityperturbation2`: the actual LSY classical location
obeys the same affine change as the ordered particles, at every phase
of the positive variance-time comparison. -/
theorem freeClassicalLocation_scale_centeredDiagonalEntries {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (b : ℝ) (i : Fin n) :
    freeClassicalLocation (a • centeredDiagonalEntries b u) (a^2*t) i =
      a*(freeClassicalLocation u t i-b) := by
  let α := if Even n then (1:ℝ) else 1/2
  let p := ((i : ℝ)+α)/(n : ℝ)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : 0 < α ∧ α ≤ 1 := by dsimp only [α]; split <;> norm_num
  have hp : 0 < p := div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα.1) hN
  have hp₁ : p ≤ 1 := by
    apply (div_le_one hN).mpr
    have hStep : (i : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact (add_le_add le_rfl hα.2).trans hStep
  change sInf {E : ℝ | p ≤ ∫ x in Iic E, freeDensity (a • centeredDiagonalEntries b u) (a^2*t) x} = _
  rw [sInf_freeDensityMassThreshold_scale_centeredDiagonalEntries hn u ha ht hp hp₁ b]
  rfl

end LevyProbe
