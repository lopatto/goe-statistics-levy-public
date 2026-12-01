module

public import Gaussian.ShortRangeComparisonCoreNorms
public import Gaussian.ShortRangeComparisonSpatialEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform profile and mean-norm inputs for the actual pathwise drift estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A single deterministic constant gives all seven height and mass
bounds used in the signed drift estimate on rigid comparison rows.
It is uniform in the chart density on a fixed positive interval. -/
theorem shortRangeKernelCauchyComparisonPaths_uniform_norm_profiles
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right large : ℕ)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmplitude : 0 ≤ amplitude)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {densityLower densityUpper : ℝ} (hDensityLower : 0 < densityLower)
    (hDensityLo : densityLower ≤ (density : ℝ)) (hDensityHi : (density : ℝ) ≤ densityUpper)
    (hNormalize : scale = (density : ℝ) * mesh)
    {s₀ s₁ t L mass peak total : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hs₁ : s₁ ∈ Icc start last)
    (ht : t ∈ Icc s₁ last) (hPeak₀ : 0 ≤ peak)
    (hMass : mesh * amplitude ≤ mass) (hTotal : scale * amplitude ≤ total)
    (hClock : 2 * (t - s₁ + s₀) * (density : ℝ) / (cutoff : ℝ) * (Real.pi + 1) ≤ L)
    (hGrid : mesh ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀))
    (ω : Ω) (core : Finset (Fin n))
    (hRigid : ∀ i ∈ core,
      |position t ω i - flatParticleGrid origin mesh i| ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀)) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let w := shortRangeComparisonKernelWeight path left right large scale amplitude source
    let age := t - s₁ + s₀
    let smoothing := min 1 (density : ℝ) * age
    let height := (t + s₁)⁻¹
    let base := Real.pi * densityLower
    let K (k : ℕ) := 4 * (3 * Real.exp L * ((k.factorial : ℝ) / base^k)) *
      max (2 * peak) (mass / (Real.pi * base))
    let J := 18 * Real.exp L * mass
    let J₂ := 108 * Real.exp L * mass
    let B := 1 + 2 * peak + K 0 + K 1 + K 2 + total + densityUpper * (J + J / base + J₂ / base^2)
    let curvature (i : Fin n) := shortRangeComparisonCauchyCurvature (Real.toNNReal age) density cutoff origin mesh
      (w s₁ ω) (position t ω i)
    (∀ i, w s₁ ω i ≤ peak / s₁) → (∀ i, w t ω i ≤ peak / t) →
    1 ≤ B ∧ (∀ x, |p.profile.value t ω x| ≤ B * height) ∧
    (∀ x, |p.profile.grad t ω x| ≤ B * (height / smoothing)) ∧
    (∀ x, |p.profile.hess t ω x| ≤ B * (height / smoothing^2)) ∧
    (∀ i, |p.diff t ω i| ≤ B * height) ∧
    scale * (∑ i ∈ core, |p.diff t ω i|) ≤ B ∧
    scale * (∑ i ∈ core, |p.grad t ω i|) ≤ B / smoothing ∧
    scale * (∑ i ∈ core, curvature i) ≤ B / smoothing^2 := by
  intro p w age smoothing height base K J J₂ B curvature hPeakStart hPeakNow
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht.1,h₀]
  have hS : 0 < smoothing := mul_pos (lt_min zero_lt_one hDensity) hAge
  have hSA : smoothing ≤ age := by
    exact (mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (density : ℝ)) hAge.le).trans_eq (one_mul _)
  have hB₀ : 0 < base := mul_pos Real.pi_pos hDensityLower
  have hH : 0 < height := inv_pos.mpr (add_pos (h₁.trans_le ht.1) h₁)
  have hMass₀ : 0 ≤ mass := (mul_nonneg hMesh hAmplitude).trans hMass
  have hTotal₀ : 0 ≤ total := (mul_nonneg hScale hAmplitude).trans hTotal
  have hUpper₀ : 0 ≤ densityUpper := density.coe_nonneg.trans hDensityHi
  have hK (k : ℕ) : 0 ≤ K k := by unfold K; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hJ₂ : 0 ≤ J₂ := by unfold J₂; positivity
  have hJB : 0 ≤ densityUpper * (J / base) := by positivity
  have hJ₂B : 0 ≤ densityUpper * (J₂ / base^2) := by positivity
  have hJU : 0 ≤ densityUpper * J := mul_nonneg hUpper₀ hJ
  have hBDef : B = 1 + 2 * peak + K 0 + K 1 + K 2 + total +
      densityUpper * J + densityUpper * (J / base) + densityUpper * (J₂ / base^2) := by unfold B; ring
  have hBounds : 1 ≤ B ∧ 2 * peak + K 0 ≤ B ∧ K 1 ≤ B ∧ K 2 ≤ B ∧
      total + densityUpper * J ≤ B ∧ densityUpper * (J / base) ≤ B ∧ densityUpper * (J₂ / base^2) ≤ B := by
    rw [hBDef]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hK 0,hK 1,hK 2,hJU,hJB,hJ₂B,hPeak₀,hTotal₀]
  let f := p.profile
  have hSpatial (k : ℕ) (x : ℝ) :
      |truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
        (fun ψ j => mesh * w s₁ ψ j) density cutoff s₀ s₀ s₁ 0 k t ω x| ≤ K k * (height / smoothing^k) := by
    have h : |truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
        (fun ψ j => mesh * w s₁ ψ j) density cutoff s₀ s₀ s₁ 0 k t ω x| ≤ K k / ((t + s₁) * age^k) :=
      abs_shortRangeKernelCauchyComparisonProfile_spatial_le path left right large hScale hAmplitude source origin
        hMesh hDensity hCutoff hDensityLower hDensityLo h₀ h₁ hs₁ ht.1 hPeak₀ hMass hClock hGrid ω hPeakStart k x
    refine h.trans ?_
    calc
      _ = K k * (height / age^k) := by dsimp only [height]; simp only [div_eq_mul_inv,mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hH.le (pow_pos hS k)
        (pow_le_pow_left₀ hS.le hSA k)) (hK k)
  have hValue (x : ℝ) : |f.value t ω x| ≤ K 0 * height := by
    have h := hSpatial 0 x
    rw [pow_zero,div_one] at h
    exact h
  have hGrad (x : ℝ) : |f.grad t ω x| ≤ B * (height / smoothing) := by
    have h := hSpatial 1 x
    rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hBounds.2.2.1 (by positivity))
  have hHess (x : ℝ) : |f.hess t ω x| ≤ B * (height / smoothing^2) :=
    (hSpatial 2 x).trans (mul_le_mul_of_nonneg_right hBounds.2.2.2.1 (by positivity))
  have hD (i : Fin n) : |p.diff t ω i| ≤ B * height := by
    have hW := (shortRangeComparisonKernelWeight_nonneg_sum path left right large hScale hAmplitude source
      (show t ∈ Icc start last from ⟨hs₁.1.trans ht.1,ht.2⟩) ω).1 i
    have ht₀ : 0 < t := h₁.trans_le ht.1
    have hPeak : |p.weight t ω i| ≤ (2 * peak) * height := by
      change |w t ω i| ≤ _
      rw [abs_of_nonneg hW]
      refine (hPeakNow i).trans ?_
      change peak / t ≤ (2 * peak) * (t + s₁)⁻¹
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ ht₀ (add_pos ht₀ h₁)).mpr
      have h := mul_le_mul_of_nonneg_left (show t + s₁ ≤ 2 * t by linarith only [ht.1]) hPeak₀
      nlinarith only [h]
    exact ((abs_sub _ _).trans (add_le_add hPeak (hValue (position t ω i)))).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hBounds.2.1 hH.le)
  have hNorms := shortRangeKernelCauchyComparisonPaths_core_norms path position r left right large hScale hAmplitude source
    origin hMesh hDensity hCutoff hNormalize h₀ hs₁ ht hMass hClock hGrid ω core hRigid
  have hBaseA : base ≤ Real.pi * (density : ℝ) := mul_le_mul_of_nonneg_left hDensityLo Real.pi_pos.le
  have hGradMass : (density : ℝ) * (J / (Real.pi * (density : ℝ))) ≤ B := by
    refine (mul_le_mul hDensityHi ?_ (by positivity) hUpper₀).trans hBounds.2.2.2.2.2.1
    exact div_le_div_of_nonneg_left hJ hB₀ hBaseA
  have hCurvMass : (density : ℝ) * (J₂ / (Real.pi * (density : ℝ))^2) ≤ B := by
    refine (mul_le_mul hDensityHi ?_ (by positivity) hUpper₀).trans hBounds.2.2.2.2.2.2
    exact div_le_div_of_nonneg_left hJ₂ (sq_pos_of_pos hB₀) (pow_le_pow_left₀ hB₀.le hBaseA 2)
  refine ⟨hBounds.1,fun x => (hValue x).trans (mul_le_mul_of_nonneg_right ?_ hH.le),hGrad,hHess,hD,
    hNorms.1.trans ((add_le_add hTotal (mul_le_mul_of_nonneg_right hDensityHi hJ)).trans hBounds.2.2.2.2.1),?_,?_⟩
  · exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) hPeak₀)).trans hBounds.2.1
  · exact hNorms.2.1.trans ((div_le_div_of_nonneg_right hGradMass hAge.le).trans
      (div_le_div_of_nonneg_left (by linarith only [hBounds.1] : 0 ≤ B) hS hSA))
  · exact hNorms.2.2.trans ((div_le_div_of_nonneg_right hCurvMass (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by linarith only [hBounds.1] : 0 ≤ B) (sq_pos_of_pos hS)
        (pow_le_pow_left₀ hS.le hSA 2)))

end LevyProbe
