module

public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.ShortRangeComparisonExteriorMasses
public import Gaussian.ShortRangeInitialSmoothingDominance
public import Gaussian.TruncatedCauchyGridNormalization
public import Gaussian.TruncatedCauchyLocalizedGridSmoothing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial comparison energy for the actual selected Cauchy profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal Matrix

namespace LevyProbe

/-- At the chosen starting time the actual comparison is exactly the
sampled smoothing matrix at age `s₀` applied to the selected kernel column. -/
theorem shortRangeKernelCauchyComparisonPaths_value_start_eq_mulVec
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ) (scale amplitude : ℝ)
    (source : Fin n) (origin mesh : ℝ) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ : ℝ} (h₀ : 0 < s₀) (ω : Ω) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source origin mesh
      density cutoff s₀ s₁
    p.value s₁ ω = (sampledTruncatedCauchyKernel (Real.toNNReal s₀) density cutoff origin mesh
      (position s₁ ω)).mulVec (p.weight s₁ ω) := by
  intro p
  funext i
  let w := shortRangeComparisonKernelWeight path left right radius scale amplitude source s₁ ω
  have h := shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius scale amplitude
    source origin mesh hDensity hCutoff h₀ (le_refl s₁) ω 0 (position s₁ ω i)
  simp only [iteratedDeriv_zero,sub_self,zero_add] at h
  change p.value s₁ ω i = truncatedCauchyGridSmoothing (Real.toNNReal s₀) density cutoff origin mesh w
    (position s₁ ω i) at h
  rw [h]
  unfold Matrix.mulVec dotProduct truncatedCauchyGridSmoothing truncatedCauchyFiniteSmoothing sampledTruncatedCauchyKernel
  exact Finset.sum_congr rfl fun j _ => by
    change mesh * w j * _ = (mesh * _) * w j
    ring

/-- `universalityperturbation2`: the initial norm in LSY v4 (3.105)
is bounded with the actual masked conductance and the physical Cauchy
profile. The row normalization, quadratic reciprocal tail, and off-core
error remain explicit. -/
theorem shortRangeKernelCauchyComparisonPaths_initial_energy_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ) (hRadius : 0 < radius)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hCount : scale * (n : ℝ) ≤ 1)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 < mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hNormalize : scale = (density : ℝ) * mesh) {s₀ s₁ R E : ℝ} (h₀ : 0 < s₀) (hE : 0 ≤ E)
    (ω : Ω) (core : Finset (Fin n)) (hOrder : StrictMono (position s₁ ω))
    (hRigid : ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ radius →
      |position s₁ ω j - flatParticleGrid origin mesh j| ≤ Real.pi * (density : ℝ) * s₀)
    (hLeft : ∀ i ∈ core, R < position s₁ ω i - origin)
    (hRight : ∀ i ∈ core, R < origin + (n : ℝ) * mesh - position s₁ ω i) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source origin mesh
      density cutoff s₀ s₁
    let rate := shortRangeIndexRate left right radius scale (position s₁ ω)
    let u := 2 * s₀ * (density : ℝ) / (cutoff : ℝ)
    let γ := Real.pi * (density : ℝ) * s₀
    let rowError := mesh * (3 * Real.exp (u * (Real.pi + 1)) / γ) +
      2 * Real.exp ((2 * s₀ * (density : ℝ) - R) / (cutoff : ℝ))
    let tailMass := (2 * (density : ℝ) * s₀ * Real.exp u / mesh) * (2 / (radius : ℝ))
    (∀ i ∉ core, |p.diff s₁ ω i| ≤ E) →
    scale * (∑ i, (p.diff s₁ ω i)^2) ≤
      (4 * (1 + rowError) * (2 * s₀ * Real.exp u)) *
          (scale * shortRangeDirichletEnergy rate (p.weight s₁ ω)) +
      (4 * (rowError + tailMass)^2 + 2 * tailMass^2) *
          (scale * (∑ i, (p.weight s₁ ω i)^2)) + E^2 := by
  intro p rate u γ rowError tailMass hExterior
  let τ := Real.toNNReal s₀
  let z := position s₁ ω
  let P := sampledTruncatedCauchyKernel τ density cutoff origin mesh z
  have hτ : 0 < τ := Real.toNNReal_pos.mpr h₀
  have hτEq : (τ : ℝ) = s₀ := Real.coe_toNNReal _ h₀.le
  have hγ : 0 < γ := by unfold γ; positivity
  have hP := shortRangeKernelCauchyComparisonPaths_value_start_eq_mulVec path position r left right radius scale amplitude
    source origin mesh hDensity hCutoff h₀ (s₁ := s₁) ω
  have hRow (i : Fin n) (hi : i ∈ core) : |(∑ j, P i j) - 1| ≤ rowError := by
    have h := abs_sampledTruncatedCauchyKernel_row_sub_one_le hτ hDensity hCutoff origin hMesh.le z i (hLeft i hi)
      (hRight i hi)
    dsimp only at h
    rw [hτEq,Real.coe_toNNReal _ hγ.le] at h
    exact h
  have hNear (i : Fin n) (hi : i ∈ core) (j : Fin n) (hij : i ≠ j) (hDist : Nat.dist i.val j.val ≤ radius) :
      P i j ≤ (2 * s₀ * Real.exp u) * rate i j := by
    have h := sampledTruncatedCauchyKernel_le_shortRangeIndexRate hτ hDensity hCutoff origin hMesh hNormalize z
      (show shortRangeIndexAdjacent left right radius i j from ⟨hij,Or.inl hDist⟩) (hOrder.injective.ne hij)
      (hτEq ▸ hRigid i hi j hDist)
    rw [hτEq] at h
    exact h
  have hL := sampledTruncatedCauchyKernel_smoothing_error_on hτ hDensity hCutoff core origin hMesh z
    (fun i hi => hτEq ▸ hRigid i hi i (by simp)) hRadius (by unfold rowError; positivity)
    (by positivity : 0 ≤ 2 * s₀ * Real.exp u) rate (shortRangeIndexRate_nonneg left right radius hScale z)
    hNear hRow (p.weight s₁ ω)
  dsimp only at hL
  rw [hτEq] at hL
  have hLocal : scale * (∑ i ∈ core, (p.diff s₁ ω i)^2) ≤
      (4 * (1 + rowError) * (2 * s₀ * Real.exp u)) *
          (scale * shortRangeDirichletEnergy rate (p.weight s₁ ω)) +
      (4 * (rowError + tailMass)^2 + 2 * tailMass^2) *
          (scale * (∑ i, (p.weight s₁ ω i)^2)) := by
    have hEq (i : Fin n) : p.diff s₁ ω i = p.weight s₁ ω i - P.mulVec (p.weight s₁ ω) i := by
      unfold ShortRangeComparisonPaths.diff
      rw [hP]
    simp_rw [hEq]
    refine (mul_le_mul_of_nonneg_left hL hScale).trans_eq ?_
    change scale * ((4 * (1 + rowError) * (2 * s₀ * Real.exp u)) *
        shortRangeDirichletEnergy rate (p.weight s₁ ω) +
      (4 * (rowError + tailMass)^2 + 2 * tailMass^2) * (∑ i,(p.weight s₁ ω i)^2)) = _
    ring
  have hCount' : scale * (Fintype.card (Fin n) : ℝ) ≤ 1 := by simpa only [Fintype.card_fin] using hCount
  have hTail := (shortRange_scaled_exterior_ito_masses_le core (p.diff s₁ ω) (p.diff s₁ ω) (p.diff s₁ ω)
    hScale hCount' hE hE hE hExterior hExterior hExterior).2
  rw [← Finset.sum_sdiff (Finset.subset_univ core),mul_add]
  exact (add_le_add hTail hLocal).trans_eq (add_comm _ _)

end LevyProbe
