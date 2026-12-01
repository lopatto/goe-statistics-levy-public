module

public import Gaussian.ShortRangeComparisonActualBlockMass
public import Gaussian.TruncatedCauchySmoothingCollapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Collapse of the normalized actual smoothing to its continuum point source.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the physical prefactor is the flat
grid mesh. In the remaining continuum convolution the starting kernel
has mass one, allowing the clipped first-moment estimate (3.165). -/
theorem abs_shortRangeKernelCauchyComparisonPaths_scaled_value_sub_pointSource_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ)
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmp : 0 < amplitude) (hNormalize : scale * amplitude = 1)
    (source : Fin n) (origin : ℝ) {mesh width C : ℝ} (hMesh : 0 < mesh) (hWidth : 0 < width) (hC : 0 ≤ C)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc start last) (ht : s₁ ≤ t)
    (hSmall : width ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀)) (ω : Ω) (i : Fin n) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s₁
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius scale (path ω))
    let age := t - s₁ + s₀
    let γ := Real.pi * (density : ℝ) * age
    let u := 2 * age * (density : ℝ) / (cutoff : ℝ)
    let B := 3 * Real.exp (u * (Real.pi + 1)) * (Real.pi⁻¹ * γ⁻¹)
    (∀ j, U start s₁ j source ≤ C * mesh *
      (width / (width^2 + (mesh * ((j.val : ℝ) - (source.val : ℝ)))^2))) →
    |scale * p.value t ω i - mesh * truncatedCauchyLebesgueDensity (Real.toNNReal age) density cutoff
      (position t ω i - flatParticleGrid origin mesh source)| ≤
      mesh * (16 * B * C * (width / γ) * (2 + Real.log (γ / width))) := by
  intro p U age γ u B hProfile
  let τ := Real.toNNReal age
  let z := position t ω i
  let w (j : Fin n) := U start s₁ j source
  let labels (j : Fin n) : ℤ := j.val
  let grid := flatParticleGrid (n := n) origin mesh
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht,h₀]
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hAge
  have hτEq : (τ : ℝ) = age := Real.coe_toNNReal _ hAge.le
  have hW : p.weight s₁ ω = fun j => amplitude * w j :=
    shortRangeComparisonKernelWeight_eq_scaled_column path left right radius hScale amplitude source hs₁ ω
  have hWeight := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hScale hAmp.le source hs₁ ω
  have hWeightNonneg : ∀ j, 0 ≤ p.weight s₁ ω j := hWeight.1
  have hWeightTotal : ∑ j, p.weight s₁ ω j = amplitude := hWeight.2
  rw [hW] at hWeightNonneg hWeightTotal
  have hw (j : Fin n) : 0 ≤ w j := by
    have hj := hWeightNonneg j
    exact nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hj) hAmp
  have hMass : (∑ j, w j) = 1 := by
    rw [← Finset.mul_sum] at hWeightTotal
    exact mul_left_cancel₀ hAmp.ne' (hWeightTotal.trans (mul_one amplitude).symm)
  have hValue : p.value t ω i = truncatedCauchyGridSmoothing τ density cutoff origin mesh
      (p.weight s₁ ω) z := by
    have h := shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right radius scale amplitude
      source origin mesh hDensity hCutoff h₀ ht ω 0 z
    simp only [iteratedDeriv_zero] at h
    exact h
  let F := truncatedCauchyFiniteSmoothing Finset.univ grid w τ density cutoff
  have hScaled : scale * p.value t ω i = mesh * F z := by
    rw [hValue,hW]
    unfold truncatedCauchyGridSmoothing F truncatedCauchyFiniteSmoothing
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hEq : scale * (mesh * (amplitude * w j) *
          truncatedCauchyLebesgueDensity τ density cutoff (z - grid j)) =
        (scale * amplitude) * (mesh * (w j * truncatedCauchyLebesgueDensity τ density cutoff (z - grid j))) := by ring
    change scale * (mesh * (amplitude * w j) * truncatedCauchyLebesgueDensity τ density cutoff (z - grid j)) =
      mesh * (w j * truncatedCauchyLebesgueDensity τ density cutoff (z - grid j))
    rw [hEq,hNormalize,one_mul]
  have hLabs : Set.InjOn labels (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro j _ k _ he
    apply Fin.ext
    change (j.val : ℤ) = (k.val : ℤ) at he
    exact_mod_cast he
  have hP (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
      w j ≤ C * mesh * (width / (width^2 + (mesh * ((labels j : ℝ) - (labels source : ℝ)))^2)) := by
    simpa only [labels,Int.cast_natCast] using hProfile j
  have hCen (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n)))
      (_ : |mesh * ((labels j : ℝ) - (labels source : ℝ))| ≤ Real.pi * (density : ℝ) * (τ : ℝ)) :
      |grid j - grid source| ≤ 1 * |mesh * ((labels j : ℝ) - (labels source : ℝ))| := by
    rw [one_mul,show grid j - grid source = mesh * ((labels j : ℝ) - (labels source : ℝ)) by
      simp only [grid,flatParticleGrid,labels,Int.cast_natCast]
      ring]
  have h := abs_truncatedCauchyFiniteSmoothing_sub_center_le hτ hDensity hCutoff hWidth hMesh hC (le_refl (1 : ℝ))
    (hτEq ▸ hSmall) Finset.univ labels hLabs (labels source) grid w (grid source) z hMass (fun j _ => hw j) hP hCen
  dsimp only at h
  rw [hτEq,mul_one] at h
  rw [hScaled,← mul_sub,abs_mul,abs_of_pos hMesh]
  exact mul_le_mul_of_nonneg_left h hMesh.le

end LevyProbe
