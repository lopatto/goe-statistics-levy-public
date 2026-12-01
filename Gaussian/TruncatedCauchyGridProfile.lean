module

public import Gaussian.TruncatedCauchyProfile
public import Gaussian.ShortRangeDistanceTail
public import Mathlib.Data.Matrix.Mul

/-! Bounds on the continuum kernel sampled near the flat particle coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: flat reference particle positions. -/
def flatParticleGrid {n : ℕ} (left mesh : ℝ) (i : Fin n) : ℝ :=
  left + (i.val : ℝ) * mesh

theorem abs_flatParticleGrid_sub {n : ℕ} (left mesh : ℝ) (hMesh : 0 ≤ mesh) (i j : Fin n) :
    |flatParticleGrid left mesh i - flatParticleGrid left mesh j| =
      mesh * (Nat.dist i.val j.val : ℝ) := by
  have hEq : flatParticleGrid left mesh i - flatParticleGrid left mesh j =
      ((i.val : ℝ) - (j.val : ℝ)) * mesh := by
    unfold flatParticleGrid
    ring
  rw [hEq, abs_mul, abs_of_nonneg hMesh, mul_comm |(i.val : ℝ) - (j.val : ℝ)|]
  congr 1
  rcases le_total i.val j.val with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- `universalityperturbation2`: sample the Lebesgue density with the mesh
factor that makes a continuum mass of one correspond to a discrete row
mass of one. -/
def sampledTruncatedCauchyKernel {n : ℕ} (time density cutoff : ℝ≥0)
    (left mesh : ℝ) (position : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => mesh *
    truncatedCauchyLebesgueDensity time density cutoff (position i - flatParticleGrid left mesh j)

theorem sampledTruncatedCauchyKernel_nonneg {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (left : ℝ)
    {mesh : ℝ} (hMesh : 0 ≤ mesh) (position : Fin n → ℝ) (i j : Fin n) :
    0 ≤ sampledTruncatedCauchyKernel time density cutoff left mesh position i j :=
  mul_nonneg hMesh ((truncatedCauchyLebesgueDensity_spec hTime hDensity hCutoff).1 _)

/-- `universalityperturbation2`: when each particle lies within one Cauchy
scale of its grid position, the sampled smoothing weights are dominated
by an inverse-square bound on distinct indices (LSY v4 (3.104)). -/
theorem sampledTruncatedCauchyKernel_le_inv_sq {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 < mesh) (position : Fin n → ℝ)
    (hShift : ∀ i, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ)) (i j : Fin n) (hij : i ≠ j) :
    sampledTruncatedCauchyKernel time density cutoff left mesh position i j ≤
      (2 * (density : ℝ) * (time : ℝ) *
        Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh) *
        ((Nat.dist i.val j.val : ℝ)^2)⁻¹ := by
  let d : ℝ := Nat.dist i.val j.val
  let γ := Real.pi * (density : ℝ) * (time : ℝ)
  let x := position i - flatParticleGrid left mesh j
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.dist_pos_of_ne (fun h => hij (Fin.ext h))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hTriangle := abs_add_le x (flatParticleGrid left mesh i - position i)
  have hSumEq : x + (flatParticleGrid left mesh i - position i) =
      flatParticleGrid left mesh i - flatParticleGrid left mesh j := by dsimp [x]; ring
  rw [hSumEq, abs_flatParticleGrid_sub left mesh hMesh.le i j,
    abs_sub_comm (flatParticleGrid left mesh i) (position i)] at hTriangle
  have hD : mesh * d ≤ |x| + γ := hTriangle.trans (add_le_add le_rfl (hShift i))
  have hD₂ := (sq_le_sq₀ (by positivity) (by positivity)).mpr hD
  have hLower : (mesh * d)^2 / 2 ≤ x^2 + γ^2 := by
    nlinarith only [hD₂, sq_nonneg (|x| - γ), sq_abs x]
  have hProfile := truncatedCauchyLebesgueDensity_le_cauchyPDF hTime hDensity hCutoff x
  have hScale : (Real.toNNReal γ : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  change truncatedCauchyLebesgueDensity time density cutoff x ≤
    Real.exp u * cauchyPDFReal 0 (Real.toNNReal γ) x at hProfile
  rw [cauchyPDFReal_def, sub_zero, hScale] at hProfile
  change mesh * truncatedCauchyLebesgueDensity time density cutoff x ≤
    ((2 * (density : ℝ) * (time : ℝ) * Real.exp u) / mesh) * (d^2)⁻¹
  calc
    _ ≤ mesh * (Real.exp u * (Real.pi⁻¹ * γ * (x^2 + γ^2)⁻¹)) :=
      mul_le_mul_of_nonneg_left hProfile hMesh.le
    _ ≤ mesh * (Real.exp u * (Real.pi⁻¹ * γ * ((mesh * d)^2 / 2)⁻¹)) := by
      gcongr
    _ = _ := by
      dsimp [γ]
      field_simp [hMesh.ne', hd.ne', Real.pi_pos.ne']

/-- `universalityperturbation2`: the sampled smoothing kernel has a
uniform reciprocal-cutoff tail in both its rows and columns, provided
the positions stay within one Cauchy scale of the grid. -/
theorem sampledTruncatedCauchyKernel_tail_sum_le {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 < mesh) (position : Fin n → ℝ)
    (hShift : ∀ i, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ)) (i : Fin n) {radius : ℕ} (hRadius : 0 < radius) :
    let P := sampledTruncatedCauchyKernel time density cutoff left mesh position
    let A := Finset.univ.filter (fun j : Fin n => radius < Nat.dist i.val j.val)
    let C := 2 * (density : ℝ) * (time : ℝ) *
      Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh
    (∑ j ∈ A, P i j) ≤ C * (2 / (radius : ℝ)) ∧ (∑ j ∈ A, P j i) ≤ C * (2 / (radius : ℝ)) := by
  let P := sampledTruncatedCauchyKernel time density cutoff left mesh position
  let A := Finset.univ.filter (fun j : Fin n => radius < Nat.dist i.val j.val)
  let C := 2 * (density : ℝ) * (time : ℝ) *
    Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDistinct (j : Fin n) (hj : j ∈ A) : i ≠ j := by
    intro h
    subst j
    have h' := (Finset.mem_filter.mp hj).2
    rw [Nat.dist_self] at h'
    omega
  have hMass : (∑ j ∈ A, C * ((Nat.dist i.val j.val : ℝ)^2)⁻¹) ≤ C * (2 / (radius : ℝ)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_dist_gt_le i hRadius) hC
  constructor
  · refine (Finset.sum_le_sum fun j hj => ?_).trans hMass
    exact sampledTruncatedCauchyKernel_le_inv_sq hTime hDensity hCutoff left hMesh position
      hShift i j (hDistinct j hj)
  · refine (Finset.sum_le_sum fun j hj => ?_).trans hMass
    have h := sampledTruncatedCauchyKernel_le_inv_sq hTime hDensity hCutoff left hMesh position
      hShift j i (hDistinct j hj).symm
    rwa [Nat.dist_comm j.val i.val] at h

end LevyProbe
