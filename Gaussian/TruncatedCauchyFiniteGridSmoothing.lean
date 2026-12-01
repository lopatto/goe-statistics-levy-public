module

public import Gaussian.TruncatedCauchyFiniteSmoothing
public import Gaussian.TruncatedCauchySampledDerivativeMass

/-! Bounds for a finite continuum smoothing with regular grid sites. -/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped BigOperators NNReal Matrix

namespace LevyProbe

/-- `universalityperturbation2`: continuum smoothing of particle weights
using the normalized flat-grid sampling measure (LSY v4 (3.100)). -/
def truncatedCauchyGridSmoothing {n : ℕ} (time density cutoff : ℝ≥0)
    (left mesh : ℝ) (weights : Fin n → ℝ) : ℝ → ℝ :=
  truncatedCauchyFiniteSmoothing Finset.univ (flatParticleGrid left mesh)
    (fun j => mesh * weights j) time density cutoff

theorem truncatedCauchyGridSmoothing_at_position {n : ℕ} (time density cutoff : ℝ≥0)
    (left mesh : ℝ) (weights position : Fin n → ℝ) (i : Fin n) :
    truncatedCauchyGridSmoothing time density cutoff left mesh weights (position i) =
      (sampledTruncatedCauchyKernel time density cutoff left mesh position).mulVec weights i := by
  unfold truncatedCauchyGridSmoothing truncatedCauchyFiniteSmoothing sampledTruncatedCauchyKernel
    Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `universalityperturbation2`: the derivatives of the smoothed
continuum profile are bounded in terms of the maximum starting weight. -/
theorem abs_iteratedDeriv_truncatedCauchyGridSmoothing_le {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (weights : Fin n → ℝ)
    {maxWeight : ℝ} (hW : 0 ≤ maxWeight) (hWeights : ∀ j, 0 ≤ weights j)
    (hWeightsBound : ∀ j, weights j ≤ maxWeight) (k : ℕ) (x : ℝ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff left mesh weights) x| ≤
      (3 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)) *
        maxWeight * (1 + mesh / (γ : ℝ)) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let C := 3 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)
  let p := cauchyPDFReal 0 γ
  let D := iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff)
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD (j : Fin n) : |D (x - flatParticleGrid left mesh j)| ≤
      C * p (flatParticleGrid left mesh j - x) := by
    have h := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le hTime hDensity hCutoff k
      (x - flatParticleGrid left mesh j)
    change |D (x - flatParticleGrid left mesh j)| ≤ C * p (x - flatParticleGrid left mesh j) at h
    rw [show p (x - flatParticleGrid left mesh j) = p (flatParticleGrid left mesh j - x) by
      simp only [p, cauchyPDFReal_def, sub_zero, sub_sq_comm]] at h
    exact h
  unfold truncatedCauchyGridSmoothing
  rw [iteratedDeriv_truncatedCauchyFiniteSmoothing _ _ _ hTime hDensity hCutoff]
  change |∑ j, (mesh * weights j) * D (x - flatParticleGrid left mesh j)| ≤
    C * maxWeight * (1 + mesh / (γ : ℝ))
  calc
    _ ≤ ∑ j, (mesh * weights j) * |D (x - flatParticleGrid left mesh j)| := by
      have h := Finset.abs_sum_le_sum_abs
        (fun j => (mesh * weights j) * D (x - flatParticleGrid left mesh j)) Finset.univ
      simpa only [abs_mul, abs_of_nonneg hMesh, abs_of_nonneg (hWeights _)] using h
    _ ≤ ∑ j, (mesh * maxWeight) * (C * p (flatParticleGrid left mesh j - x)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hWeightsBound j) hMesh) (hD j)
        (abs_nonneg _) (mul_nonneg hMesh hW)
    _ = C * maxWeight * (mesh * ∑ j, p (flatParticleGrid left mesh j - x)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mesh_mul_sum_cauchyPDFReal_flat_le hγ x left hMesh)
      (mul_nonneg hC hW)

/-- `universalityperturbation2`: the absolute first and second derivative
masses used for Itô's formula are bounded by the starting weighted mass.
The same bound holds at every spatial derivative order. -/
theorem mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyGridSmoothing_le {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (weights position : Fin n → ℝ)
    (hWeights : ∀ j, 0 ≤ weights j)
    (hRigid : ∀ i, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ)) (k : ℕ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    mesh * (∑ i, |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff left mesh weights)
      (position i)|) ≤
      ((9 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)) *
        (1 + mesh / (γ : ℝ))) * (mesh * ∑ j, weights j) := by
  let D := iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff)
  simp_rw [truncatedCauchyGridSmoothing,
    iteratedDeriv_truncatedCauchyFiniteSmoothing _ _ _ hTime hDensity hCutoff]
  exact mesh_mul_sum_abs_weighted_profile_le
    (fun i j => D (position i - flatParticleGrid left mesh j)) weights hMesh hWeights
    (fun j => mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyDensity_le
      hTime hDensity hCutoff left hMesh position hRigid k (flatParticleGrid left mesh j))

end LevyProbe
