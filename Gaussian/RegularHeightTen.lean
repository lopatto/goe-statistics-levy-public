module

public import Gaussian.GOEFlow

/-! The affine regular start retains the original height-ten window. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- A height-one regular input is regular through height ten on the
same matrix and energy interval, with only a fixed change of constant. -/
theorem regularAt_height_ten_of_one {n : ℕ} {x : UpperEntries n} {E G g A : ℝ}
    (hN : 1 ≤ (n:ℝ)) (hg : g ≤ 1) (h : RegularAt x E G g 1 A) :
    RegularAt x E G g 10 (10*A) := by
  have hA : 0 < A := zero_lt_one.trans h.1
  have hTen : A ≤ 10*A := by linarith only [hA]
  refine ⟨h.1.trans_le hTen,h.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN hTen),?_⟩
  intro e η he
  by_cases hη : η ≤ 1
  · obtain ⟨hL,hU⟩ := h.2.2 e η ⟨he.1,he.2.1,he.2.2.1,hη⟩
    exact ⟨(one_div_le_one_div_of_le hA hTen).trans_lt hL,hU.trans hTen⟩
  · have hη₀ : 1 ≤ η := (lt_of_not_ge hη).le
    obtain ⟨hL,hU⟩ := h.2.2 e 1 ⟨he.1,zero_lt_one,hg,le_rfl⟩
    have hP : 0 < (traceResolvent x e 1).im := (one_div_pos.mpr hA).trans hL
    obtain ⟨hLow,hHigh⟩ := traceResolvent_im_height x e (by norm_num : (0:ℝ) < 1) hη₀
    have hCompare : 1/(10:ℝ) ≤ 1/η :=
      one_div_le_one_div_of_le he.2.1 he.2.2.2
    constructor
    · calc
        _ = (1/(10:ℝ))*(1/A) := by ring
        _ < (1/(10:ℝ))*(traceResolvent x e 1).im := mul_lt_mul_of_pos_left hL (by norm_num)
        _ ≤ (1/η)*(traceResolvent x e 1).im := mul_le_mul_of_nonneg_right hCompare hP.le
        _ ≤ _ := hLow
    · calc
        _ ≤ (η/1)*(traceResolvent x e 1).im := hHigh
        _ ≤ (10:ℝ)*A := by rw [div_one]; exact mul_le_mul he.2.2.2 hU hP.le (by norm_num)

end LevyProbe
