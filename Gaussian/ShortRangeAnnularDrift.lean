module

public import Gaussian.ShortRangeAnnularQuadrature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancellation of the drift across opposite annulus directions. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

private theorem abs_inv_sub_inv_le_of_close {r s error : ℝ}
    (hRadius : 0 < r) (hSmall : error ≤ r / 2) (hShift : |s - r| ≤ error) :
    |s⁻¹ - r⁻¹| ≤ 2 * error / r^2 := by
  have hs : r / 2 ≤ s := by linarith only [(abs_le.mp hShift).1, hSmall]
  have hsPos : 0 < s := by linarith only [hs, hRadius]
  have hError : 0 ≤ error := (abs_nonneg _).trans hShift
  rw [show s⁻¹ - r⁻¹ = (r - s) / (s * r) by field_simp [hRadius.ne', hsPos.ne'],
    abs_div, abs_sub_comm, abs_of_pos (mul_pos hsPos hRadius)]
  calc
    _ ≤ error / (s * r) := div_le_div_of_nonneg_right hShift (mul_nonneg hsPos.le hRadius.le)
    _ ≤ error / ((r / 2) * r) := div_le_div_of_nonneg_left hError (by positivity)
      (mul_le_mul_of_nonneg_right hs hRadius.le)
    _ = _ := by field_simp [hRadius.ne']

/-- `universalityperturbation2`: the odd annular force cancels on the
flat grid, and perturbing both particle gaps costs the rigidity error
divided by the inner radius (LSY v4 (3.152)–(3.153)). -/
theorem abs_shortRangeAnnularDrift_le {mesh error : ℝ} (hMesh : 0 < mesh)
    (hError : 0 ≤ error) (k n : ℕ) (hk : 0 < k) (hSmall : error ≤ (k : ℝ) * mesh / 2)
    (plus minus : ℕ → ℝ)
    (hPlus : ∀ j < n, |plus j - ((k + (j + 1) : ℕ) : ℝ) * mesh| ≤ error)
    (hMinus : ∀ j < n, |minus j - ((k + (j + 1) : ℕ) : ℝ) * mesh| ≤ error) :
    |mesh * (∑ j ∈ Finset.range n, ((minus j)⁻¹ - (plus j)⁻¹))| ≤ 4 * error / ((k : ℝ) * mesh) := by
  let r (j : ℕ) : ℝ := ((k + (j + 1) : ℕ) : ℝ) * mesh
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hPart (j : ℕ) (hj : j ∈ Finset.range n) : |(minus j)⁻¹ - (plus j)⁻¹| ≤
      (4 * error / mesh^2) * (((k + (j + 1) : ℕ) : ℝ)^2)⁻¹ := by
    have hOrder : (k : ℝ) * mesh ≤ r j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k (j + 1)) hMesh.le
    have hSmall' : error ≤ r j / 2 := hSmall.trans (by gcongr)
    have hL := abs_inv_sub_inv_le_of_close (hr j) hSmall' (hMinus j (Finset.mem_range.mp hj))
    have hR := abs_inv_sub_inv_le_of_close (hr j) hSmall' (hPlus j (Finset.mem_range.mp hj))
    calc
      _ ≤ |(minus j)⁻¹ - (r j)⁻¹| + |(r j)⁻¹ - (plus j)⁻¹| := abs_sub_le _ _ _
      _ ≤ 2 * error / (r j)^2 + 2 * error / (r j)^2 := by
        rw [abs_sub_comm (r j)⁻¹ (plus j)⁻¹]
        exact add_le_add hL hR
      _ = _ := by dsimp [r]; rw [mul_pow, div_mul_eq_div_div]; ring
  rw [abs_mul, abs_of_pos hMesh]
  calc
    _ ≤ mesh * (∑ j ∈ Finset.range n, |(minus j)⁻¹ - (plus j)⁻¹|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hMesh.le
    _ ≤ mesh * (∑ j ∈ Finset.range n, (4 * error / mesh^2) *
        (((k + (j + 1) : ℕ) : ℝ)^2)⁻¹) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPart) hMesh.le
    _ ≤ mesh * ((4 * error / mesh^2) * (k : ℝ)⁻¹) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_shifted_inv_sq_le k n hk) (by positivity)) hMesh.le
    _ = _ := by
      field_simp [hMesh.ne', show (k : ℝ) ≠ 0 by positivity]

end LevyProbe
