module

public import Gaussian.ShortRangeCutoffWeights
public import Gaussian.ShortRangeFiniteSpeedScales

/-! The physical gap and initial rigidity imply the required exponential budgets. -/

@[expose] public section

namespace LevyProbe

/-- At the width (R W/N), the source has bounded exponential weight, while
a cut separated by `cR W^2/N` acquires an exponent of at least `cW`. -/
theorem shortRange_finiteSpeed_weight_scale {N R W c : ℝ} (hN : 0 < N) (hR : 0 < R)
    (hW : 0 < W) {L p : ℝ} (hInitial : L ≤ R*W/N) (hTarget : c*R*W^2/N ≤ p) :
    let ν := N/(R*W)
    ν*L ≤ 1 ∧ c*W ≤ ν*p := by
  intro ν
  have hRW : 0 < R*W := mul_pos hR hW
  have hν : 0 ≤ ν := (div_pos hN hRW).le
  have hOne : ν*(R*W/N) = 1 := by
    dsimp only [ν]
    field_simp [hN.ne',hR.ne',hW.ne']
  have hLinear : ν*(c*R*W^2/N) = c*W := by
    dsimp only [ν]
    field_simp [hN.ne',hR.ne',hW.ne']
  exact ⟨(mul_le_mul_of_nonneg_left hInitial hν).trans_eq hOne,
    hLinear.symm.trans_le (mul_le_mul_of_nonneg_left hTarget hν)⟩

end LevyProbe
