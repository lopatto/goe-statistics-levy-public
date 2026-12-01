module

public import Gaussian.ShortRangeAnnulusScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selecting an integer near radius under the physical large cutoff. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- An integer near radius balances the two core defects. It fits within
the large label mask even when the real continuum cutoff lies in the
following mesh cell, and its whole near-edge segment stays within the
Cauchy curvature scale. -/
theorem exists_shortRangeComparisonInnerMask {large : ℕ} {mesh rigidity age density cutoff : ℝ}
    (hMesh : 0 < mesh) (hRigid : 0 ≤ rigidity) (hAge : 0 < age) (hDensity : 0 < density)
    (hSmall : 16 * (rigidity + mesh) ≤ min 1 density * age)
    (hClock : density * age ≤ cutoff) (hCutoff : cutoff ≤ (large : ℝ) * mesh + mesh) :
    let smoothing := min 1 density * age
    ∃ k : ℕ, 0 < k ∧ k ≤ large ∧ 4 * rigidity ≤ (k : ℝ) * mesh ∧
      (k : ℝ) * mesh + 2 * rigidity ≤ Real.pi * density * age ∧
      (rigidity + mesh) / ((k : ℝ) * mesh) ≤ Real.sqrt ((rigidity + mesh) / smoothing) ∧
      ((k : ℝ) * mesh) / smoothing ≤ 2 * Real.sqrt ((rigidity + mesh) / smoothing) := by
  intro smoothing
  have hSmooth : 0 < smoothing := mul_pos (lt_min zero_lt_one hDensity) hAge
  obtain ⟨k,hk,hRig,hUpper,hRatio,hRatio'⟩ := exists_shortRangeAnnulusScale hMesh hRigid hSmooth hSmall
  have hMeshMin : mesh ≤ smoothing / 2 := by linarith only [hMesh,hRigid,hSmall]
  have hCl : smoothing ≤ density * age := mul_le_mul_of_nonneg_right (min_le_right _ _) hAge.le
  have hIn : (k : ℝ) * mesh ≤ (large : ℝ) * mesh := by
    linarith only [hUpper,hMeshMin,hCl,hClock,hCutoff]
  have hkLarge : k ≤ large := by
    exact_mod_cast (le_of_mul_le_mul_right hIn hMesh : (k : ℝ) ≤ large)
  have hPi : density * age ≤ Real.pi * density * age := by
    rw [mul_assoc Real.pi]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
  have hWidth : (k : ℝ) * mesh + 2 * rigidity ≤ Real.pi * density * age := by
    linarith only [hUpper,hSmall,hMesh,hRigid,hCl,hPi]
  exact ⟨k,hk,hkLarge,hRig,hWidth,hRatio,hRatio'⟩

end LevyProbe
