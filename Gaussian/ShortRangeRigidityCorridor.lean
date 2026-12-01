module

public import Gaussian.FlatParticleRigidity
public import Gaussian.ShortRangeGeneratorMatrix
public import Gaussian.ShortRangeMatrixBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rigidity between interior labels bounds omitted jumps across the entire corridor. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- `universalityperturbation2`: to bound a long jump crossing a rigid
bulk corridor, only the two ends of the corridor need rigidity. The
actual jump endpoints may lie beyond the bulk (LSY v4 (4.70)). -/
theorem inv_sq_gap_le_of_rigidity_corridor {n : ℕ} (z : Fin n → ℝ) (hMono : StrictMono z)
    (left : ℝ) {mesh error : ℝ} (hMesh : 0 < mesh) {i j l r : Fin n}
    (hi : i ≤ l) (hj : r ≤ j) (hlr : l < r)
    (hL : |z l - flatParticleGrid left mesh l| ≤ error)
    (hR : |z r - flatParticleGrid left mesh r| ≤ error)
    (hSeparation : 4 * error ≤ mesh * (Nat.dist l.val r.val : ℝ)) :
    ((z i - z j)^2)⁻¹ ≤ (4 / mesh^2) * ((Nat.dist l.val r.val : ℝ)^2)⁻¹ := by
  let d : ℝ := Nat.dist l.val r.val
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.dist_pos_of_ne (fun h => hlr.ne (Fin.ext h))
  have hGap := abs_abs_gap_sub_flat_le left mesh hMesh.le z l r
  have hShift := (abs_le.mp (hGap.trans (add_le_add hL hR))).1
  have hBulk : mesh * d / 2 ≤ |z l - z r| := by
    change 4 * error ≤ mesh * d at hSeparation
    change -(error + error) ≤ |z l - z r| - mesh * d at hShift
    linarith only [hSeparation, hShift]
  have hWide : |z l - z r| ≤ |z i - z j| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hMono hlr).le),
      abs_of_nonpos (sub_nonpos.mpr (hMono (hi.trans_lt (hlr.trans_le hj))).le)]
    have hFirst := hMono.monotone hi
    have hSecond := hMono.monotone hj
    linarith only [hFirst, hSecond]
  have hPos : 0 < mesh * d / 2 := by positivity
  have hSq : (mesh * d / 2)^2 ≤ (z i - z j)^2 := by
    rw [← sq_abs (z i - z j)]
    exact (sq_le_sq₀ hPos.le (abs_nonneg _)).mpr (hBulk.trans hWide)
  have hTarget : 0 < (z i - z j)^2 := by
    rw [← sq_abs (z i - z j)]
    exact sq_pos_of_pos (hPos.trans_le (hBulk.trans hWide))
  change ((z i - z j)^2)⁻¹ ≤ (4 / mesh^2) * (d^2)⁻¹
  calc
    _ ≤ ((mesh * d / 2)^2)⁻¹ := (inv_le_inv₀ hTarget (sq_pos_of_pos hPos)).mpr hSq
    _ = _ := by field_simp [hMesh.ne', hd.ne']; ring

/-- `universalityperturbation2`: a symmetric inverse-square rate tail
has absolute row and column norm bounded by the same reciprocal range
(LSY v4 (4.59)–(4.60)). -/
theorem shortRangeGeneratorMatrix_absSumBound_le_of_dist {n radius : ℕ}
    (hRadius : 0 < radius) (rate : Fin n → Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hRate : ∀ i j, 0 ≤ rate i j) (hSym : ∀ i j, rate i j = rate j i)
    (hZero : ∀ i j, i ≠ j → Nat.dist i.val j.val ≤ radius → rate i j = 0)
    (hBound : ∀ i j, radius < Nat.dist i.val j.val →
      rate i j ≤ C * ((Nat.dist i.val j.val : ℝ)^2)⁻¹) :
    MatrixAbsSumBound (shortRangeGeneratorMatrix rate) (4 * C / (radius : ℝ)) := by
  refine ⟨by positivity, shortRangeGeneratorMatrix_sum_abs_row_le_of_dist hRadius rate hC hRate hZero hBound,
    ?_⟩
  intro j
  simp_rw [shortRangeGeneratorMatrix_comm rate hSym _ j]
  exact shortRangeGeneratorMatrix_sum_abs_row_le_of_dist hRadius rate hC hRate hZero hBound j

end LevyProbe
