module

public import Gaussian.TruncatedCauchyGridProfile

/-! Deterministic consequences of flat-grid rigidity for inverse Dyson gaps. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- `universalityperturbation2`: the error in an absolute particle gap is
bounded by the two endpoint errors in the particle locations. -/
theorem abs_abs_gap_sub_flat_le {n : ℕ} (left mesh : ℝ) (hMesh : 0 ≤ mesh)
    (position : Fin n → ℝ) (i j : Fin n) :
    abs (|position i - position j| - mesh * (Nat.dist i.val j.val : ℝ)) ≤
      |position i - flatParticleGrid left mesh i| + |position j - flatParticleGrid left mesh j| := by
  rw [← abs_flatParticleGrid_sub left mesh hMesh i j]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show position i - position j -
      (flatParticleGrid left mesh i - flatParticleGrid left mesh j) =
        (position i - flatParticleGrid left mesh i) + -(position j - flatParticleGrid left mesh j) by ring]
  simpa only [abs_neg] using abs_add_le
    (position i - flatParticleGrid left mesh i) (-(position j - flatParticleGrid left mesh j))

private theorem mul_sub_gaps_pos {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {i j : Fin n} (hij : i ≠ j) :
    0 < (x i - x j) * (y i - y j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx h)) (sub_neg.mpr (hy h))
  · exact mul_pos (sub_pos.mpr (hx h)) (sub_pos.mpr (hy h))

private theorem abs_gap_le_of_rigid {n : ℕ} (left : ℝ) {mesh error : ℝ}
    (hMesh : 0 ≤ mesh) (hError : 0 ≤ error)
    (position : Fin n → ℝ)
    (hRigid : ∀ i, |position i - flatParticleGrid left mesh i| ≤ error)
    {i j : Fin n} (hij : i ≠ j) :
    |position i - position j| ≤
      (mesh + 2 * error) * (Nat.dist i.val j.val : ℝ) := by
  let d : ℝ := Nat.dist i.val j.val
  have hD : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast Nat.succ_le_of_lt (Nat.dist_pos_of_ne (fun h => hij (Fin.ext h)))
  have hClose := abs_abs_gap_sub_flat_le left mesh hMesh position i j
  have hSub := (abs_le.mp (hClose.trans (add_le_add (hRigid i) (hRigid j)))).2
  have hProduct := mul_le_mul_of_nonneg_left hD hError
  change |position i - position j| ≤ (mesh + 2 * error) * d
  change |position i - position j| - mesh * d ≤ error + error at hSub
  nlinarith only [hSub, hProduct]

private theorem abs_gap_ge_of_rigid {n : ℕ} (left : ℝ) {mesh error : ℝ}
    (hMesh : 0 ≤ mesh) (position : Fin n → ℝ)
    (hRigid : ∀ i, |position i - flatParticleGrid left mesh i| ≤ error)
    (i j : Fin n) (hDistance : 4 * error ≤ mesh * (Nat.dist i.val j.val : ℝ)) :
    mesh * (Nat.dist i.val j.val : ℝ) / 2 ≤ |position i - position j| := by
  have hClose := abs_abs_gap_sub_flat_le left mesh hMesh position i j
  have hSub := (abs_le.mp (hClose.trans (add_le_add (hRigid i) (hRigid j)))).1
  linarith only [hDistance, hSub]

/-- `universalityperturbation2`: bulk rigidity gives the inverse-square
lower bound for the product of comparison gaps. Multiplication by
`(n : ℝ)⁻¹` gives the lower bound for the Dyson comparison rate. -/
theorem inv_gap_product_ge_of_flat_rigidity {n : ℕ} (left : ℝ) {mesh δx δy : ℝ}
    (hMesh : 0 < mesh) (hδx : 0 ≤ δx) (hδy : 0 ≤ δy)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hRigidX : ∀ i, |x i - flatParticleGrid left mesh i| ≤ δx)
    (hRigidY : ∀ i, |y i - flatParticleGrid left mesh i| ≤ δy)
    (i j : Fin n) (hij : i ≠ j) :
    ((mesh + 2 * δx) * (mesh + 2 * δy))⁻¹ * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤
      ((x i - x j) * (y i - y j))⁻¹ := by
  let d : ℝ := Nat.dist i.val j.val
  have hD : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.dist_pos_of_ne (fun h => hij (Fin.ext h))
  have hXY := mul_sub_gaps_pos hx hy hij
  have hProd : (x i - x j) * (y i - y j) ≤ (mesh + 2 * δx) * (mesh + 2 * δy) * d^2 := by
    rw [← abs_of_pos hXY, abs_mul]
    have hBound := mul_le_mul
      (abs_gap_le_of_rigid left hMesh.le hδx x hRigidX hij)
      (abs_gap_le_of_rigid left hMesh.le hδy y hRigidY hij)
      (abs_nonneg _) (by positivity)
    change |x i - x j| * |y i - y j| ≤ ((mesh + 2 * δx) * (mesh + 2 * δy)) * d^2
    convert hBound using 1
    ring
  change ((mesh + 2 * δx) * (mesh + 2 * δy))⁻¹ * (d^2)⁻¹ ≤ _
  rw [← mul_inv]
  exact (inv_le_inv₀ (by positivity) hXY).mpr hProd

/-- `universalityperturbation2`: gaps extending well beyond the rigidity
error obey the inverse-square upper bound. -/
theorem inv_gap_product_le_of_flat_rigidity {n : ℕ} (left : ℝ) {mesh δx δy : ℝ}
    (hMesh : 0 < mesh)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hRigidX : ∀ i, |x i - flatParticleGrid left mesh i| ≤ δx)
    (hRigidY : ∀ i, |y i - flatParticleGrid left mesh i| ≤ δy)
    (i j : Fin n) (hij : i ≠ j)
    (hFarX : 4 * δx ≤ mesh * (Nat.dist i.val j.val : ℝ))
    (hFarY : 4 * δy ≤ mesh * (Nat.dist i.val j.val : ℝ)) :
    ((x i - x j) * (y i - y j))⁻¹ ≤
      (4 / mesh^2) * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ := by
  let d : ℝ := Nat.dist i.val j.val
  have hD : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.dist_pos_of_ne (fun h => hij (Fin.ext h))
  have hXY := mul_sub_gaps_pos hx hy hij
  have hProd : (mesh * d / 2)^2 ≤ (x i - x j) * (y i - y j) := by
    rw [← abs_of_pos hXY, abs_mul, pow_two]
    exact mul_le_mul (abs_gap_ge_of_rigid left hMesh.le x hRigidX i j hFarX)
      (abs_gap_ge_of_rigid left hMesh.le y hRigidY i j hFarY)
      (by positivity) (abs_nonneg _)
  calc
    _ ≤ ((mesh * d / 2)^2)⁻¹ :=
      (inv_le_inv₀ hXY (by positivity)).mpr hProd
    _ = (4 / mesh^2) * (d^2)⁻¹ := by
      field_simp [hMesh.ne', hD.ne']
      ring

end LevyProbe
