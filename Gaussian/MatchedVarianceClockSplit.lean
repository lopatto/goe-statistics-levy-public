module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! A continuous matched energy dilation determines an exact variance split. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Choose the deterministic starting time so that the elapsed time,
after the actual density and padding normalizations, has the prescribed
clock. No monotonicity of the density or clock function is required. -/
theorem exists_matched_varianceClock_split
    {t width κ aLo aHi target : ℝ} (hWidth : 0 ≤ width) (hκ : 0 < κ)
    (hLower : 0 < aLo) (hTarget : 0 < target)
    {a : ℝ → ℝ} (hA : ContinuousOn a (Icc (t-width) t))
    (hBounds : ∀ s ∈ Icc (t-width) t, a s ∈ Icc aLo aHi)
    (hReach : target ≤ κ*aLo^2*width) :
    ∃ s ∈ Icc (t-width) t, s < t ∧ κ*(a s)^2*(t-s) = target ∧
      target/(κ*aHi^2) ≤ t-s ∧ t-s ≤ target/(κ*aLo^2) := by
  let I := Icc (t-width) t
  let F (s : ℝ) := -(κ*(a s)^2*(t-s))
  have hEnds : t-width ≤ t := sub_le_self _ hWidth
  have hF : ContinuousOn F I :=
    ((continuousOn_const.mul (hA.pow 2)).mul (continuousOn_const.sub continuousOn_id)).neg
  have hStart : F (t-width) ≤ -target := by
    have hDensity := (hBounds (t-width) (left_mem_Icc.mpr hEnds)).1
    unfold F
    rw [show t-(t-width) = width by ring]
    exact neg_le_neg (hReach.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLower.le hDensity 2) hκ.le) hWidth))
  have hEnd : F t = 0 := by unfold F; rw [sub_self,mul_zero,neg_zero]
  obtain ⟨s,hs,hValue⟩ := intermediate_value_Icc hEnds hF
    (show -target ∈ Icc (F (t-width)) (F t) from ⟨hStart,hEnd.symm ▸ neg_nonpos.mpr hTarget.le⟩)
  have hValue' : κ*(a s)^2*(t-s) = target := by unfold F at hValue; exact neg_injective hValue
  have hs' : s < t := by
    by_contra! h
    have hz : s = t := le_antisymm hs.2 h
    rw [hz,sub_self,mul_zero] at hValue'
    exact hTarget.ne' hValue'.symm
  obtain ⟨hLo,hHi⟩ := hBounds s hs
  have ha : 0 < a s := hLower.trans_le hLo
  have haHi : 0 < aHi := ha.trans_le hHi
  have hPosLo : 0 < κ*aLo^2 := mul_pos hκ (sq_pos_of_pos hLower)
  have hPosHi : 0 < κ*aHi^2 := mul_pos hκ (sq_pos_of_pos haHi)
  refine ⟨s,hs,hs',hValue',?_ ,?_⟩
  · apply (div_le_iff₀ hPosHi).2
    rw [← hValue',mul_comm (t-s)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hHi 2) hκ.le) (sub_nonneg.mpr hs.2)
  · apply (le_div_iff₀ hPosLo).2
    rw [← hValue',mul_comm (t-s)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLower.le hLo 2) hκ.le) (sub_nonneg.mpr hs.2)

end LevyProbe
