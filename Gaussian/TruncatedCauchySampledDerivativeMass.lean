module

public import Gaussian.CauchyGridMass
public import Gaussian.TruncatedCauchyDerivativeProfile

/-! Uniform sampled and weighted spatial derivative masses for the continuum smoothing. -/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the sampled derivative envelope has
bounded mass on any grid with displacements at most one Cauchy scale. -/
theorem mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyDensity_le
    {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (position : Fin n → ℝ)
    (hRigid : ∀ i, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ)) (k : ℕ) (x : ℝ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    mesh * (∑ i : Fin n, |iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff)
      (position i - x)|) ≤
      (9 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)) *
        (1 + mesh / (γ : ℝ)) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let C := 3 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  have hγReal : (γ : ℝ) = Real.pi * (density : ℝ) * (time : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBound (i : Fin n) :
      |iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff) (position i - x)| ≤
        C * cauchyPDFReal 0 γ (position i - x) :=
    abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le hTime hDensity hCutoff k (position i - x)
  have hm := mesh_mul_sum_cauchyPDFReal_rigid_le hγ x left hMesh position
    (fun i => (hγReal.symm ▸ hRigid i))
  calc
    _ ≤ mesh * ∑ i : Fin n, C * cauchyPDFReal 0 γ (position i - x) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hBound i) hMesh
    _ = C * (mesh * ∑ i : Fin n, cauchyPDFReal 0 γ (position i - x)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ C * (3 * (1 + mesh / (γ : ℝ))) := mul_le_mul_of_nonneg_left hm hC
    _ = _ := by dsimp [C, u, γ]; ring

/-- `universalityperturbation2`: a column bound transfers to positive
finite weights by the triangle inequality and rearranging the sums. -/
theorem mesh_mul_sum_abs_weighted_profile_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (values : ι → κ → ℝ) (weights : κ → ℝ) {mesh bound : ℝ} (hMesh : 0 ≤ mesh)
    (hWeights : ∀ j, 0 ≤ weights j) (hColumn : ∀ j, mesh * (∑ i, |values i j|) ≤ bound) :
    mesh * (∑ i, |∑ j, (mesh * weights j) * values i j|) ≤
      bound * (mesh * ∑ j, weights j) := by
  calc
    _ ≤ mesh * (∑ i, ∑ j, (mesh * weights j) * |values i j|) := by
      apply mul_le_mul_of_nonneg_left _ hMesh
      apply Finset.sum_le_sum
      intro i _
      have h := Finset.abs_sum_le_sum_abs (fun j => (mesh * weights j) * values i j) Finset.univ
      simpa only [abs_mul, abs_of_nonneg (mul_nonneg hMesh (hWeights _))] using h
    _ = ∑ j, (mesh * weights j) * (mesh * ∑ i, |values i j|) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, (mesh * weights j) * bound :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hColumn j) (mul_nonneg hMesh (hWeights j))
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

end LevyProbe
