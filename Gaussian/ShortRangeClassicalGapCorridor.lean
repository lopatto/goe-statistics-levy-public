module

public import Gaussian.ShortRangeRigidityCorridor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical gaps across bulk corridors close to nonflat classical locations. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- Rigidity of two endpoints gives an additive bound on their gap error. -/
theorem abs_abs_particle_gap_sub_reference_le {n : ℕ} (z reference : Fin n → ℝ) (i j : Fin n) :
    abs (|z i-z j| - |reference i-reference j|) ≤ |z i-reference i| + |z j-reference j| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show z i-z j-(reference i-reference j) = (z i-reference i)-(z j-reference j) by ring]
  simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (z i-reference i) 0 (z j-reference j)

/-- `universalityperturbation2`: a broad bulk comparison needs only a
lower bound on the classical spacing between the two interior anchors.
The omitted jump endpoints can lie outside the bulk. -/
theorem inv_sq_gap_le_of_classical_rigidity_corridor {n : ℕ} (z reference : Fin n → ℝ)
    (hMono : StrictMono z) {mesh error : ℝ} (hMesh : 0 < mesh) {i j l r : Fin n}
    (hi : i ≤ l) (hj : r ≤ j) (hlr : l < r)
    (hL : |z l-reference l| ≤ error) (hR : |z r-reference r| ≤ error)
    (hClassical : mesh*(Nat.dist l.val r.val : ℝ) ≤ |reference l-reference r|)
    (hSeparation : 4*error ≤ mesh*(Nat.dist l.val r.val : ℝ)) :
    ((z i-z j)^2)⁻¹ ≤ (4/mesh^2)*((Nat.dist l.val r.val : ℝ)^2)⁻¹ := by
  let d : ℝ := Nat.dist l.val r.val
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.dist_pos_of_ne (fun h => hlr.ne (Fin.ext h))
  have hAbs : abs (|z l-z r| - |reference l-reference r|) ≤ error+error :=
    (abs_abs_particle_gap_sub_reference_le z reference l r).trans (add_le_add hL hR)
  have hLower := (abs_le.mp hAbs).1
  have hBulk : mesh*d/2 ≤ |z l-z r| := by
    change mesh*d ≤ |reference l-reference r| at hClassical
    change 4*error ≤ mesh*d at hSeparation
    linarith only [hLower,hClassical,hSeparation]
  have hWide : |z l-z r| ≤ |z i-z j| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hMono hlr).le),
      abs_of_nonpos (sub_nonpos.mpr (hMono (hi.trans_lt (hlr.trans_le hj))).le)]
    linarith only [hMono.monotone hi, hMono.monotone hj]
  have hPos : 0 < mesh*d/2 := by positivity
  have hGap := hBulk.trans hWide
  have hSq : (mesh*d/2)^2 ≤ (z i-z j)^2 := by
    rw [← sq_abs (z i-z j)]
    exact (sq_le_sq₀ hPos.le (abs_nonneg _)).mpr hGap
  have hTarget : 0 < (z i-z j)^2 := by
    rw [← sq_abs (z i-z j)]
    exact sq_pos_of_pos (hPos.trans_le hGap)
  change ((z i-z j)^2)⁻¹ ≤ (4/mesh^2)*(d^2)⁻¹
  calc
    _ ≤ ((mesh*d/2)^2)⁻¹ := (inv_le_inv₀ hTarget (sq_pos_of_pos hPos)).mpr hSq
    _ = _ := by field_simp [hMesh.ne',hd.ne']; ring

end LevyProbe
