module

public import Gaussian.TruncatedCauchyFiniteGridSmoothing
public import Gaussian.TruncatedCauchyLocalTaylor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform and localized derivative norms for the continuum smoothing. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the finite continuum smoothing can be
bounded using either the maximum initial weight or its total mass.
Together these bounds give the time profile in LSY v4 (3.118). -/
theorem abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_min {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (weights : Fin n → ℝ)
    {maxWeight : ℝ} (hW : 0 ≤ maxWeight) (hWeights : ∀ j, 0 ≤ weights j)
    (hWeightsBound : ∀ j, weights j ≤ maxWeight) (k : ℕ) (x : ℝ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let A := 3 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)
    |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff left mesh weights) x| ≤
      min (A * maxWeight * (1 + mesh / (γ : ℝ)))
        (A * (Real.pi⁻¹ * (γ : ℝ)⁻¹) * (mesh * ∑ j, weights j)) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let A := 3 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply le_min (abs_iteratedDeriv_truncatedCauchyGridSmoothing_le hTime hDensity hCutoff
    left hMesh weights hW hWeights hWeightsBound k x)
  have h := abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le_cauchy Finset.univ
    (flatParticleGrid left mesh) (fun j => mesh * weights j) hTime hDensity hCutoff k x
  change |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff left mesh weights) x| ≤
    A * (Real.pi⁻¹ * (γ : ℝ)⁻¹) * (mesh * ∑ j, weights j)
  refine h.trans ?_
  change A * (∑ j, |mesh * weights j| * cauchyPDFReal 0 γ (x - flatParticleGrid left mesh j)) ≤ _
  calc
    _ ≤ A * (∑ j, (mesh * weights j) * (Real.pi⁻¹ * (γ : ℝ)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply Finset.sum_le_sum
      intro j _
      have hW' : 0 ≤ mesh * weights j := mul_nonneg hMesh (hWeights j)
      rw [abs_of_nonneg hW']
      apply mul_le_mul_of_nonneg_left _ hW'
      have h := abs_iteratedDeriv_cauchyPDFReal_le_uniform hγ 0 (x - flatParticleGrid left mesh j)
      simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul,
        abs_of_nonneg (cauchyPDF_pos 0 hγ.ne' _).le] using h
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- `universalityperturbation2`: sampled spatial derivative mass may
be bounded using rigidity only on the observation set. -/
theorem mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyGridSmoothing_on_le {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (core : Finset (Fin n)) (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (weights position : Fin n → ℝ)
    (hWeights : ∀ j, 0 ≤ weights j)
    (hRigid : ∀ i ∈ core, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ)) (k : ℕ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    mesh * (∑ i ∈ core, |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff left mesh weights)
      (position i)|) ≤
      ((9 * Real.exp (u * (Real.pi + 1)) * ((k.factorial : ℝ) / (γ : ℝ)^k)) *
        (1 + mesh / (γ : ℝ))) * (mesh * ∑ j, weights j) := by
  let z (i : Fin n) := if i ∈ core then position i else flatParticleGrid left mesh i
  let f := iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff left mesh weights)
  have hZ (i : Fin n) : |z i - flatParticleGrid left mesh i| ≤ Real.pi * (density : ℝ) * (time : ℝ) := by
    by_cases hi : i ∈ core
    · simpa [z, hi] using hRigid i hi
    · simp [z, hi, show 0 ≤ Real.pi * (density : ℝ) * (time : ℝ) by positivity]
  have hMass := mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyGridSmoothing_le hTime hDensity hCutoff
    left hMesh weights z hWeights hZ k
  change mesh * (∑ i ∈ core, |f (position i)|) ≤ _
  calc
    _ = mesh * (∑ i ∈ core, |f (z i)|) := by
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp [z, hi]
    _ ≤ mesh * (∑ i, |f (z i)|) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ core) (fun _ _ _ => abs_nonneg _)) hMesh
    _ ≤ _ := hMass

/-- `universalityperturbation2`: the curvature envelopes used for
near-edge Taylor remainders have a controlled sampled mass in the bulk. -/
theorem mesh_mul_sum_truncatedCauchyGridCurvature_on_le {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density)
    (core : Finset (Fin n)) (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (weights position : Fin n → ℝ)
    (hWeights : ∀ j, 0 ≤ weights j)
    (hRigid : ∀ i ∈ core, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ)) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let C := 18 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)^2
    mesh * (∑ i ∈ core, C * ∑ j, (mesh * weights j) *
      cauchyPDFReal 0 γ (position i - flatParticleGrid left mesh j)) ≤
      C * (3 * (1 + mesh / (γ : ℝ))) * (mesh * ∑ j, weights j) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let C := 18 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)^2
  let z (i : Fin n) := if i ∈ core then position i else flatParticleGrid left mesh i
  let p (i j : Fin n) := cauchyPDFReal 0 γ (z i - flatParticleGrid left mesh j)
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hγReal : (γ : ℝ) = Real.pi * (density : ℝ) * (time : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hZ (i : Fin n) : |z i - flatParticleGrid left mesh i| ≤ (γ : ℝ) := by
    rw [hγReal]
    by_cases hi : i ∈ core
    · simpa [z, hi] using hRigid i hi
    · simp [z, hi, show 0 ≤ Real.pi * (density : ℝ) * (time : ℝ) by positivity]
  have hp (i j : Fin n) : 0 ≤ p i j := (cauchyPDF_pos 0 hγ.ne' _).le
  have hColumn (j : Fin n) : mesh * (∑ i, |p i j|) ≤ 3 * (1 + mesh / (γ : ℝ)) := by
    simp_rw [abs_of_nonneg (hp _ _)]
    exact mesh_mul_sum_cauchyPDFReal_rigid_le hγ (flatParticleGrid left mesh j) left hMesh z hZ
  have hMass := mesh_mul_sum_abs_weighted_profile_le p weights hMesh hWeights hColumn
  have hNonneg (i : Fin n) : 0 ≤ ∑ j, (mesh * weights j) * p i j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hMesh (hWeights j)) (hp i j)
  simp only [abs_of_nonneg (hNonneg _)] at hMass
  change mesh * (∑ i ∈ core, C * ∑ j, (mesh * weights j) *
    cauchyPDFReal 0 γ (position i - flatParticleGrid left mesh j)) ≤ _
  have hCore : (∑ i ∈ core, C * ∑ j, (mesh * weights j) *
      cauchyPDFReal 0 γ (position i - flatParticleGrid left mesh j)) =
      ∑ i ∈ core, C * ∑ j, (mesh * weights j) * p i j := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [p, z, ite_eq_left hi]
  rw [hCore]
  calc
    _ ≤ mesh * (∑ i, C * ∑ j, (mesh * weights j) * p i j) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ core)
        (fun i _ _ => mul_nonneg hC (hNonneg i))) hMesh
    _ = C * (mesh * ∑ i, ∑ j, (mesh * weights j) * p i j) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMass hC).trans_eq (by ring)

end LevyProbe
