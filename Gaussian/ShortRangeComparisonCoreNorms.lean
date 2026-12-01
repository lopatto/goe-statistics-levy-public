module

public import Gaussian.ShortRangeComparisonActualCurvature
public import Gaussian.ShortRangeComparisonCauchyNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mean norms of the actual cutoff profile on rigid observation labels. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- Exact normalization of the profile and curvature masses, with the
core `L¹` difference controlled by conservation of the selected kernel
column. These are the mean norms in LSY v4 (3.118). -/
theorem shortRangeKernelCauchyComparisonPaths_core_norms
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right large : ℕ)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmplitude : 0 ≤ amplitude)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hNormalize : scale = (density : ℝ) * mesh)
    {s₀ s₁ t L mass : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc start last) (ht : t ∈ Icc s₁ last)
    (hMass : mesh * amplitude ≤ mass)
    (hClock : 2 * (t - s₁ + s₀) * (density : ℝ) / (cutoff : ℝ) * (Real.pi + 1) ≤ L)
    (hGrid : mesh ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀))
    (ω : Ω) (core : Finset (Fin n))
    (hRigid : ∀ i ∈ core,
      |position t ω i - flatParticleGrid origin mesh i| ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀)) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let w := shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ω
    let age := t - s₁ + s₀
    let base := Real.pi * (density : ℝ)
    let C (i : Fin n) := shortRangeComparisonCauchyCurvature (Real.toNNReal age) density cutoff origin mesh w
      (position t ω i)
    scale * (∑ i ∈ core, |p.diff t ω i|) ≤ scale * amplitude + (density : ℝ) * (18 * Real.exp L * mass) ∧
    scale * (∑ i ∈ core, |p.grad t ω i|) ≤ (density : ℝ) * (18 * Real.exp L * mass / base) / age ∧
    scale * (∑ i ∈ core, C i) ≤ (density : ℝ) * (108 * Real.exp L * mass / base^2) / age^2 := by
  intro p w age base C
  let τ := Real.toNNReal age
  let γ := Real.toNNReal (base * (τ : ℝ))
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht.1,h₀]
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hAge
  have hτEq : (τ : ℝ) = age := Real.coe_toNNReal _ hAge.le
  have hBase : 0 < base := mul_pos Real.pi_pos hDensity
  have hγEq : (γ : ℝ) = base * age := by dsimp only [γ]; rw [hτEq, Real.coe_toNNReal _ (by positivity)]
  have hγ : 0 < (γ : ℝ) := hγEq ▸ mul_pos hBase hAge
  have hW := shortRangeComparisonKernelWeight_nonneg_sum path left right large hScale hAmplitude source hs₁ ω
  have hSum : mesh * (∑ i, w i) ≤ mass := by rw [show (∑ i, w i) = amplitude from hW.2]; exact hMass
  have hMass₀ : 0 ≤ mass := (mul_nonneg hMesh hAmplitude).trans hMass
  have hL (k : ℕ) := mesh_mul_sum_abs_iteratedDeriv_truncatedCauchyGridSmoothing_on_le_shiftedTime
    hDensity hCutoff h₀ ht.1 hClock core origin hMesh hGrid w (position t ω) hW.1 hSum hRigid k
  have hF (i : Fin n) : p.value t ω i = iteratedDeriv 0 (truncatedCauchyGridSmoothing τ density cutoff origin mesh w)
      (position t ω i) :=
    shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source origin mesh
      hDensity hCutoff h₀ ht.1 ω 0 (position t ω i)
  have hG (i : Fin n) : p.grad t ω i = iteratedDeriv 1 (truncatedCauchyGridSmoothing τ density cutoff origin mesh w)
      (position t ω i) :=
    shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source origin mesh
      hDensity hCutoff h₀ ht.1 ω 1 (position t ω i)
  have hWt := shortRangeComparisonKernelWeight_nonneg_sum path left right large hScale hAmplitude source
    (show t ∈ Icc start last from ⟨hs₁.1.trans ht.1,ht.2⟩) ω
  have hWmass : scale * (∑ i ∈ core, |p.weight t ω i|) ≤ scale * amplitude := by
    have hNN (i : Fin n) : 0 ≤ p.weight t ω i := hWt.1 i
    have hTotal : ∑ i, p.weight t ω i = amplitude := hWt.2
    simp only [abs_of_nonneg (hNN _)]
    rw [← hTotal]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ core)
      fun i _ _ => hNN i) hScale
  have hProfile (k : ℕ) : scale * (∑ i ∈ core,
      |iteratedDeriv k (truncatedCauchyGridSmoothing τ density cutoff origin mesh w) (position t ω i)|) ≤
      (density : ℝ) * ((18 * Real.exp L * ((k.factorial : ℝ) / base^k) * mass) / age^k) := by
    rw [hNormalize,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL k) hDensity.le
  refine ⟨?_,?_,?_⟩
  · have hV : scale * (∑ i ∈ core, |p.diff t ω i|) ≤
        scale * ((∑ i ∈ core, |p.weight t ω i|) + ∑ i ∈ core, |p.value t ω i|) := by
      rw [← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => abs_sub _ _) hScale
    rw [mul_add] at hV
    refine hV.trans (add_le_add hWmass ?_)
    simp_rw [hF]
    simpa only [Nat.factorial_zero,Nat.cast_one,pow_zero,div_one,mul_one] using hProfile 0
  · simp_rw [hG]
    refine (hProfile 1).trans_eq ?_
    simp only [Nat.factorial_one,Nat.cast_one,pow_one,div_eq_mul_inv]
    ring
  · have hRaw := mesh_mul_sum_shortRangeComparisonCauchyCurvature_le (cutoff := cutoff) hτ hDensity core origin hMesh w
      (position t ω) hW.1 (fun i hi => hτEq ▸ hRigid i hi)
    have hSmall : mesh / (γ : ℝ) ≤ 1 := (div_le_one hγ).mpr (hγEq ▸ hGrid)
    have hExp : Real.exp (2 * (τ : ℝ) * (density : ℝ) / (cutoff : ℝ) * (Real.pi + 1)) ≤ Real.exp L :=
      Real.exp_le_exp.mpr (hτEq ▸ hClock)
    have hNorm : mesh * (∑ i ∈ core, C i) ≤ (108 * Real.exp L * mass / base^2) / age^2 := by
      refine hRaw.trans ?_
      change (18 * Real.exp (2 * (τ : ℝ) * (density : ℝ) / (cutoff : ℝ) * (Real.pi + 1)) / (γ : ℝ)^2 *
        (3 * (1 + mesh / (γ : ℝ)))) * (mesh * ∑ j, w j) ≤ _
      calc
        _ ≤ (18 * Real.exp L / (γ : ℝ)^2 * 6) * mass := by
          apply mul_le_mul _ hSum (mul_nonneg hMesh (Finset.sum_nonneg fun j _ => hW.1 j)) (by positivity)
          apply mul_le_mul _ (by linarith only [hSmall]) (by positivity) (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by norm_num)) (sq_nonneg _)
        _ = _ := by rw [hγEq,mul_pow]; simp only [div_eq_mul_inv,mul_inv]; ring
    rw [hNormalize,mul_assoc]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hNorm density.coe_nonneg

end LevyProbe
