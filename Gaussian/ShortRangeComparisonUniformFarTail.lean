module

public import Gaussian.ShortRangeComparisonAnalyticBracket
public import Gaussian.TruncatedCauchyDensityClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform off-core bounds for the actual cutoff-derived comparison profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- Reparametrizing the cutoff law by its density-time clock makes the
far-profile constants independent of both rank count and density. -/
theorem exists_abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_far_density_clock
    {ε W : ℝ} (hε : 0 < ε) (hW : 0 ≤ W) (D₁ D₂ : ℝ) (k : ℕ) :
    ∃ K > 0, ∀ {n : ℕ} (nearby : Finset (Fin n)) (w : Fin n → ℝ) (origin mesh N : ℝ)
      (time density cutoff : ℝ≥0) (x : ℝ),
      1 ≤ N → N^(-D₁) ≤ ((density*time:ℝ≥0):ℝ) → density*time ≤ cutoff → cutoff ≤ 1 → 0 ≤ mesh →
      (∀ j, 0 ≤ w j) → mesh*(∑ j, w j) ≤ W →
      mesh*(∑ j ∈ Finset.univ \ nearby, w j) ≤ N^(-(D₂+D₁*((k+1:ℕ):ℝ))) →
      (∀ j ∈ nearby, N^ε*(cutoff:ℝ) ≤ |x-flatParticleGrid origin mesh j|) →
      |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff origin mesh w) x| ≤ K*N^(-D₂) := by
  obtain ⟨K,hK,hTail⟩ := exists_abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_far_of_weight_tail
    (density := 1) (by norm_num) hε hW D₁ D₂ k
  refine ⟨K,hK,?_⟩
  intro n nearby w origin mesh N time density cutoff x hN hEarly hDuration hCutoff hMesh hWeights hMass hOutside hSep
  rw [truncatedCauchyGridSmoothing_eq_unitDensity]
  exact hTail nearby w origin mesh N (density*time) cutoff x hN hEarly hDuration hCutoff hMesh
    hWeights hMass hOutside hSep

universe u

/-- `universalityperturbation2`: the initial scaled kernel's far label
mass and the physical separation of exterior particles produce the far
profile gradient needed in the full counting bracket. The constant is
uniform in the finite rank count, grid, profiles and carrier. -/
theorem exists_shortRangeKernelCauchyComparisonProfile_far_grad_uniform
    {ε W D₁ D₂ : ℝ} (hε : 0 < ε) (hW : 0 ≤ W) (hD₂ : 0 ≤ D₂) :
    ∃ K > 0, ∀ {Ω : Type u} {n : ℕ} {start last : ℝ}
      (path : Ω → ShortRangeParticlePath n start last) (position : ℝ → Ω → Fin n → ℝ)
      (left right radius : ℕ) {rateScale amplitude : ℝ} (_hRate : 0 ≤ rateScale) (_hAmplitude : 0 ≤ amplitude)
      (source : Fin n) (origin : ℝ) {mesh : ℝ} (_hMesh : 0 ≤ mesh) (_hMass : mesh*amplitude ≤ W)
      {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hCutoff : 0 < cutoff) (_hCutoff₁ : cutoff ≤ 1)
      {N s₀ s₁ : ℝ} (_hN : 1 ≤ N) (_h₀ : 0 < s₀) (_h₁ : s₁ ∈ Icc start last)
      (_hAgeHi : last-s₁+s₀ ≤ 1) (good : Set Ω) (nearby core : Finset (Fin n)),
      (∀ t ∈ Icc s₁ last, N^(-D₁) ≤ ((density*Real.toNNReal (t-s₁+s₀):ℝ≥0):ℝ)) →
      (∀ t ∈ Icc s₁ last, density*Real.toNNReal (t-s₁+s₀) ≤ cutoff) →
      (∀ ω ∈ good, mesh*(∑ j ∈ Finset.univ \ nearby,
        shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω j) ≤
          N^(-(D₂+D₁*((1+1:ℕ):ℝ)))) →
      (∀ ω ∈ good, ∀ t ∈ Icc s₁ last, ∀ i ∉ core, ∀ j ∈ nearby,
        N^ε*(cutoff:ℝ) ≤ |position t ω i-flatParticleGrid origin mesh j|) →
      ∀ ω ∈ good, ∀ t ∈ Icc s₁ last, ∀ i ∉ core,
        let f := shortRangeKernelCauchyComparisonProfile path left right radius rateScale amplitude source origin mesh
          density cutoff s₀ s₁
        |f.grad t ω (position t ω i)| ≤ K/(t-s₁+s₀) := by
  obtain ⟨K,hK,hTail⟩ := exists_abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_far_density_clock hε hW D₁ D₂ 1
  refine ⟨K,hK,?_⟩
  intro Ω n start last path position left right radius rateScale amplitude hRate hAmplitude source origin mesh hMesh hMass
    density cutoff hDensity hCutoff hCutoff₁ N s₀ s₁ hN h₀ h₁ hAgeHi good nearby core hEarly hDuration hOutside hSep ω hω t ht i hi
  let age := t-s₁+s₀
  let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ ω
  have hWeight := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hRate hAmplitude source h₁ ω
  have hWmass : mesh*(∑ j, w j) ≤ W := by rw [show (∑ j, w j) = amplitude from hWeight.2]; exact hMass
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht.1,h₀]
  have hAge₁ : age ≤ 1 := by dsimp only [age]; linarith only [ht.2,hAgeHi]
  dsimp only
  change |truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
    (fun p j => mesh*shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁ p j)
    density cutoff s₀ s₀ s₁ 0 1 t ω (position t ω i)| ≤ K/age
  rw [shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius rateScale amplitude source
    origin mesh hDensity hCutoff h₀ ht.1 ω 1 (position t ω i)]
  refine (hTail nearby w origin mesh N (Real.toNNReal age) density cutoff (position t ω i)
    hN (hEarly t ht) (hDuration t ht) hCutoff₁ hMesh hWeight.1 hWmass (hOutside ω hω) (hSep ω hω t ht i hi)).trans ?_
  have hPow : N^(-D₂) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hD₂)
  have hDiv : K ≤ K/age := (le_div_iff₀ hAge).2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hAge₁ hK.le)
  exact (mul_le_mul_of_nonneg_left hPow hK.le).trans (by simpa only [mul_one] using hDiv)

end LevyProbe
