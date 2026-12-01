module

public import Gaussian.ShortRangeClassicalGapCorridor
public import Gaussian.ShortRangeRigidityRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lower jump rates from upper classical spacing in the regular bulk. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: the width of a retained edge in the
classical reference profile and rigidity at its endpoints give the
lower bound used in the finite Nash and local Sobolev estimates. -/
theorem shortRangeIndexRate_lower_of_classical_rigidity {n left right cutoff : ℕ}
    {scale mesh error : ℝ} {z reference : Fin n → ℝ} {i j : Fin n}
    (hAdj : shortRangeIndexAdjacent left right cutoff i j)
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hError : 0 ≤ error) (hOrder : StrictMono z)
    (hi : |z i-reference i| ≤ error) (hj : |z j-reference j| ≤ error)
    (hReference : |reference i-reference j| ≤ mesh*(Nat.dist i.val j.val : ℝ)) :
    (scale/(mesh+2*error)^2)*((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤
      shortRangeIndexRate left right cutoff scale z i j := by
  let d : ℝ := Nat.dist i.val j.val
  have hOne : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast Nat.succ_le_of_lt (Nat.dist_pos_of_ne (fun h => hAdj.1 (Fin.ext h)))
  have hd : 0 < d := zero_lt_one.trans_le hOne
  have hGap := (abs_le.mp ((abs_abs_particle_gap_sub_reference_le z reference i j).trans (add_le_add hi hj))).2
  have hD := mul_le_mul_of_nonneg_left hOne hError
  have hUpper : |z i-z j| ≤ (mesh+2*error)*d := by
    change |reference i-reference j| ≤ mesh*d at hReference
    linarith only [hGap,hReference,hD]
  have hUpperSq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hUpper
  rw [sq_abs] at hUpperSq
  have hz : 0 < (z i-z j)^2 := sq_pos_iff.mpr (sub_ne_zero.mpr (hOrder.injective.ne hAdj.1))
  have hInv := (inv_le_inv₀ (by positivity : 0 < ((mesh+2*error)*d)^2) hz).mpr hUpperSq
  rw [shortRangeIndexRate, ite_eq_left hAdj]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hInv hScale)
  change (scale/(mesh+2*error)^2)*(d^2)⁻¹ = scale*(((mesh+2*error)*d)^2)⁻¹
  simp only [div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- An upper bound on the index distance gives the uniform squared
normalization for the entire neighborhood used in the Nash estimate. -/
theorem one_le_shortRangeIndexRate_mul_sq_of_classical_rigidity {n left right cutoff m : ℕ}
    {scale mesh error : ℝ} {z reference : Fin n → ℝ} {i j : Fin n}
    (hAdj : shortRangeIndexAdjacent left right cutoff i j) (hd : Nat.dist i.val j.val ≤ m)
    (hScale : 0 < scale) (hMesh : 0 < mesh) (hError : 0 ≤ error) (hOrder : StrictMono z)
    (hi : |z i-reference i| ≤ error) (hj : |z j-reference j| ≤ error)
    (hReference : |reference i-reference j| ≤ mesh*(Nat.dist i.val j.val : ℝ)) :
    1 ≤ ((mesh+2*error)^2/scale)*(m:ℝ)^2*shortRangeIndexRate left right cutoff scale z i j := by
  let w := mesh+2*error
  let d : ℝ := Nat.dist i.val j.val
  have hw : 0 < w := by dsimp only [w]; positivity
  have hD : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.dist_pos_of_ne (fun h => hAdj.1 (Fin.ext h))
  have hdm : d ≤ (m:ℝ) := by dsimp only [d]; exact_mod_cast hd
  have hDD : 0 < d^2 := sq_pos_of_pos hD
  have hPow := (sq_le_sq₀ hD.le (by positivity)).mpr hdm
  have hFirst : 1 ≤ (m:ℝ)^2/(d^2) := by
    apply (le_div_iff₀ hDD).mpr
    simpa only [one_mul] using hPow
  have hLower := shortRangeIndexRate_lower_of_classical_rigidity hAdj hScale.le hMesh hError hOrder hi hj hReference
  change (scale/w^2)*(d^2)⁻¹ ≤ _ at hLower
  change 1 ≤ (w^2/scale)*(m:ℝ)^2*shortRangeIndexRate left right cutoff scale z i j
  refine hFirst.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hLower (by positivity)))
  field_simp [hScale.ne', hw.ne', hD.ne']

end LevyProbe
