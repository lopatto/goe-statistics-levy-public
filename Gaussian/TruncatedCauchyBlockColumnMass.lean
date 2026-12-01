module

public import Gaussian.TruncatedCauchyRigidColumnMass
public import Gaussian.ShortRangeBlockMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuum column normalization on an observation block with local rigidity. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators NNReal

namespace LevyProbe

variable {n : ℕ}

/-- If the source is buffered inside the observation block, every omitted
index is farther from the source than the buffer. -/
theorem shortRangeIndexBlock_compl_subset_dist_gt (center source : Fin n) {radius margin : ℕ}
    (hBuffer : Nat.dist center.val source.val + margin ≤ radius) :
    Finset.univ \ shortRangeIndexBlock center radius ⊆
      Finset.univ.filter (fun i : Fin n => margin < Nat.dist source.val i.val) := by
  intro i hi
  have hOut : radius < Nat.dist center.val i.val := lt_of_not_ge fun h =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have hTri := Nat.dist.triangle_inequality center.val source.val i.val
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩

/-- `universalityperturbation2`: local rigidity suffices for mass
normalization on the observation block. One pays the finite-interval
quadrature error and the Cauchy mass outside the buffered block. -/
theorem abs_sampledTruncatedCauchyKernel_blockColumn_sub_one_le {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (center source : Fin n) {radius margin : ℕ} (hMargin : 0 < margin)
    (hBuffer : Nat.dist center.val source.val + margin ≤ radius)
    (left : ℝ) {mesh rigidity : ℝ} (hMesh : 0 < mesh) (hRigidity : 0 ≤ rigidity)
    (hSmall : rigidity ≤ Real.pi * (density : ℝ) * (time : ℝ)) (position : Fin n → ℝ)
    (hRigid : ∀ i ∈ shortRangeIndexBlock center radius, |position i - flatParticleGrid left mesh i| ≤ rigidity)
    {R : ℝ} (hLeft : R < flatParticleGrid left mesh source - left)
    (hRight : R < left + (n : ℝ)*mesh - flatParticleGrid left mesh source) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |(∑ i ∈ shortRangeIndexBlock center radius,
      sampledTruncatedCauchyKernel time density cutoff left mesh position i source) - 1| ≤
      (9 * Real.exp (u * (Real.pi + 1)) * (rigidity / (γ : ℝ))) * (1 + mesh / (γ : ℝ)) +
      (mesh * (3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)) +
        2 * Real.exp ((2 * (time : ℝ) * (density : ℝ) - R) / (cutoff : ℝ))) +
      (2 * (density : ℝ) * (time : ℝ) * Real.exp u / mesh) * (2 / (margin : ℝ)) := by
  let block := shortRangeIndexBlock center radius
  let z (i : Fin n) := if i ∈ block then position i else flatParticleGrid left mesh i
  let P := sampledTruncatedCauchyKernel time density cutoff left mesh z
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let tail := (2 * (density : ℝ) * (time : ℝ) * Real.exp u / mesh) * (2 / (margin : ℝ))
  have hZ (i : Fin n) : |z i - flatParticleGrid left mesh i| ≤ rigidity := by
    by_cases hi : i ∈ block
    · simpa [z, hi] using hRigid i hi
    · simp [z, hi, hRigidity]
  have hSame (i : Fin n) (hi : i ∈ block) :
      sampledTruncatedCauchyKernel time density cutoff left mesh position i source = P i source := by
    simp only [P, sampledTruncatedCauchyKernel, z, ite_eq_left hi]
  have hP (i j : Fin n) : 0 ≤ P i j :=
    sampledTruncatedCauchyKernel_nonneg hTime hDensity hCutoff left hMesh.le z i j
  have hFull := abs_mesh_mul_sum_truncatedCauchyDensity_rigid_sub_one_le hTime hDensity hCutoff
    (flatParticleGrid left mesh source) left hMesh.le hRigidity hSmall z hZ hLeft hRight
  have hFullEq : (∑ i, P i source) = mesh * ∑ i,
      truncatedCauchyLebesgueDensity time density cutoff (z i - flatParticleGrid left mesh source) := by
    simp only [P, sampledTruncatedCauchyKernel, Finset.mul_sum]
  have hFar := (sampledTruncatedCauchyKernel_tail_sum_le hTime hDensity hCutoff left hMesh
    z (fun i => (hZ i).trans hSmall) source hMargin).2
  have hTail : (∑ i ∈ Finset.univ \ block, P i source) ≤ tail :=
    (Finset.sum_le_sum_of_subset_of_nonneg (shortRangeIndexBlock_compl_subset_dist_gt center source hBuffer)
      (fun i _ _ => hP i source)).trans hFar
  change |(∑ i ∈ block, sampledTruncatedCauchyKernel time density cutoff left mesh position i source) - 1| ≤ _
  rw [Finset.sum_congr rfl hSame]
  refine (abs_sub_le _ (∑ i, P i source) _).trans ?_
  rw [abs_shortRangeBlock_mass_sub_total_eq block (fun i => P i source) (fun i => hP i source), hFullEq]
  exact (add_le_add hTail hFull).trans_eq (add_comm _ _)

/-- A local column also has a uniform upper mass bound for sources
outside the inner block, where normalization to one may fail. -/
theorem sampledTruncatedCauchyKernel_blockColumn_le {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (block : Finset (Fin n))
    (source : Fin n) (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (position : Fin n → ℝ)
    (hRigid : ∀ i ∈ block, |position i - flatParticleGrid left mesh i| ≤ Real.pi * (density : ℝ) * (time : ℝ)) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    (∑ i ∈ block, sampledTruncatedCauchyKernel time density cutoff left mesh position i source) ≤
      Real.exp u * (3 * (1 + mesh / (γ : ℝ))) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let z (i : Fin n) := if i ∈ block then position i else flatParticleGrid left mesh i
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  have hγVal : (γ : ℝ) = Real.pi * (density : ℝ) * (time : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hZ (i : Fin n) : |z i - flatParticleGrid left mesh i| ≤ (γ : ℝ) := by
    rw [hγVal]
    by_cases hi : i ∈ block
    · simpa [z, hi] using hRigid i hi
    · simp [z, hi, show 0 ≤ Real.pi * (density : ℝ) * (time : ℝ) by positivity]
  let c : Fin n → ℝ := fun i => ProbabilityTheory.cauchyPDFReal 0 γ (z i - flatParticleGrid left mesh source)
  have hC (i : Fin n) : 0 ≤ c i := (ProbabilityTheory.cauchyPDF_pos 0 hγ.ne' _).le
  calc
    _ ≤ ∑ i ∈ block, mesh * (Real.exp u * c i) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ hMesh
      simpa only [c, z, ite_eq_left hi] using truncatedCauchyLebesgueDensity_le_cauchyPDF hTime hDensity hCutoff
        (position i - flatParticleGrid left mesh source)
    _ ≤ ∑ i, mesh * (Real.exp u * c i) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ block)
      (fun i _ _ => mul_nonneg hMesh (mul_nonneg (Real.exp_pos _).le (hC i)))
    _ = Real.exp u * (mesh * ∑ i, c i) := by simp only [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mesh_mul_sum_cauchyPDFReal_rigid_le hγ (flatParticleGrid left mesh source) left hMesh z hZ)
      (Real.exp_pos _).le

end LevyProbe
