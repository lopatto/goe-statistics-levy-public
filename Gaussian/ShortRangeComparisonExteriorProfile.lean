module

public import Gaussian.ShortRangeComparisonFarDerivatives
public import Gaussian.ShortRangeComparisonFarGeometry
public import Gaussian.ShortRangeComparisonCauchyObservables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitatively small actual profile fields beyond the comparison block. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

universe u

/-- Source localization and two far anchors give simultaneous power
tails for all exterior fields needed in the energy estimate. The
Hessian bound covers the entire segment of every exterior near edge. -/
theorem exists_shortRangeKernelCauchyComparisonPaths_exterior_small
    {ε mass D₁ D : ℝ} (hε : 0 < ε) (hMass₀ : 0 ≤ mass) (hD₁ : 0 ≤ D₁) :
    ∃ K > 0, ∀ {Ω : Type u} {n : ℕ} {start last : ℝ}
      (path : Ω → ShortRangeParticlePath n start last) (position r : ℝ → Ω → Fin n → ℝ)
      (left right radius coreLeft coreRight : ℕ) {scale amplitude : ℝ}
      (_hScale : 0 ≤ scale) (_hAmplitude : 0 ≤ amplitude) (source : Fin n) (origin : ℝ)
      {mesh : ℝ} (_hMesh : 0 ≤ mesh) (_hMass : mesh * amplitude ≤ mass)
      {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hCutoff : 0 < cutoff) (_hCutoff₁ : cutoff ≤ 1)
      {N s₀ s₁ t : ℝ} (_hN : 1 ≤ N) (_h₀ : 0 < s₀) (_h₁ : s₁ ∈ Icc start last) (_ht : t ∈ Icc s₁ last)
      (ω : Ω) (nearby : Finset (Fin n)) (lo hi : Fin n),
      let p := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source origin mesh
        density cutoff s₀ s₁
      let z := position t ω
      let gap := N^ε * (cutoff : ℝ)
      let E := K * N^(-D)
      left ≤ coreLeft → coreLeft ≤ coreRight → coreRight ≤ right →
      coreLeft + radius ≤ lo.val → hi.val + radius ≤ coreRight → Monotone z →
      N^(-D₁) ≤ ((density * Real.toNNReal (t - s₁ + s₀) : ℝ≥0) : ℝ) →
      density * Real.toNNReal (t - s₁ + s₀) ≤ cutoff →
      mesh * (∑ j ∈ Finset.univ \ nearby, p.weight s₁ ω j) ≤ N^(-(D + 3 * D₁)) →
      (∀ i : Fin n, i.val ∉ Icc coreLeft coreRight → p.weight t ω i ≤ N^(-D)) →
      (∀ j ∈ nearby, z lo ≤ flatParticleGrid origin mesh j - gap) →
      (∀ j ∈ nearby, flatParticleGrid origin mesh j + gap ≤ z hi) →
      (∀ i : Fin n, i.val ∉ Icc coreLeft coreRight →
        |p.diff t ω i| ≤ E ∧ |p.grad t ω i| ≤ E ∧ |p.hess t ω i| ≤ E) ∧
      (∀ i : Fin n, i.val ∉ Icc coreLeft coreRight → ∀ j, shortRangeIndexAdjacent left right radius i j →
        ∀ u ∈ uIcc (z i) (z j), |p.profile.hess t ω u| ≤ E) := by
  obtain ⟨K₀,hK₀,hP₀⟩ := exists_shortRangeKernelCauchyComparisonProfile_far_spatialPartial_uniform
    (D₁ := D₁) (D₂ := D) hε hMass₀ 0
  obtain ⟨K₁,hK₁,hP₁⟩ := exists_shortRangeKernelCauchyComparisonProfile_far_spatialPartial_uniform
    (D₁ := D₁) (D₂ := D) hε hMass₀ 1
  obtain ⟨K₂,hK₂,hP₂⟩ := exists_shortRangeKernelCauchyComparisonProfile_far_spatialPartial_uniform
    (D₁ := D₁) (D₂ := D) hε hMass₀ 2
  let K := 1 + K₀ + K₁ + K₂
  refine ⟨K,by unfold K; positivity,?_⟩
  intro Ω n start last path position r left right radius coreLeft coreRight scale amplitude hScale hAmplitude
    source origin mesh hMesh hMass density cutoff hDensity hCutoff hCutoff₁ N s₀ s₁ t hN h₀ h₁ ht
    ω nearby lo hi p z gap E hCoreL hCore hCoreR hLo hHi hOrder hAge hClock hTail hWeight hFarLo hFarHi
  have hSmall (k : ℕ) (hk : k ≤ 2) :
      mesh * (∑ j ∈ Finset.univ \ nearby, p.weight s₁ ω j) ≤
        N^(-(D + D₁ * ((k+1:ℕ):ℝ))) := by
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hk
    exact hTail.trans (Real.rpow_le_rpow_of_exponent_le hN (by
      have h := mul_le_mul_of_nonneg_left hk' hD₁
      linarith only [h]))
  have hSepPoint (i : Fin n) (hi' : i.val ∉ Icc coreLeft coreRight) : ∀ j ∈ nearby,
      gap ≤ |z i - flatParticleGrid origin mesh j| := fun j hj =>
    le_abs_sub_of_shortRangeComparisonExterior_point (by omega) (by omega) hi' hOrder (hFarLo j hj) (hFarHi j hj)
  have hSepSegment (i : Fin n) (hi' : i.val ∉ Icc coreLeft coreRight) (j : Fin n)
      (hAdjacent : shortRangeIndexAdjacent left right radius i j) (x : ℝ) (hx : x ∈ uIcc (z i) (z j)) :
      ∀ m ∈ nearby, gap ≤ |x - flatParticleGrid origin mesh m| := fun m hm =>
    le_abs_sub_of_shortRangeIndexNearSegment_exterior hCoreL hCoreR hCore hLo hHi hi' hAdjacent hOrder
      (hFarLo m hm) (hFarHi m hm) hx
  have hVal (x : ℝ) (hx : ∀ j ∈ nearby, gap ≤ |x - flatParticleGrid origin mesh j|) :
      |p.profile.value t ω x| ≤ K₀ * N^(-D) :=
    hP₀ path left right radius hScale hAmplitude source origin hMesh hMass hDensity hCutoff hCutoff₁ hN h₀ h₁ ht.1
      ω nearby x hAge hClock (hSmall 0 (by decide)) hx
  have hGrad (x : ℝ) (hx : ∀ j ∈ nearby, gap ≤ |x - flatParticleGrid origin mesh j|) :
      |p.profile.grad t ω x| ≤ K₁ * N^(-D) :=
    hP₁ path left right radius hScale hAmplitude source origin hMesh hMass hDensity hCutoff hCutoff₁ hN h₀ h₁ ht.1
      ω nearby x hAge hClock (hSmall 1 (by decide)) hx
  have hHess (x : ℝ) (hx : ∀ j ∈ nearby, gap ≤ |x - flatParticleGrid origin mesh j|) :
      |p.profile.hess t ω x| ≤ K₂ * N^(-D) :=
    hP₂ path left right radius hScale hAmplitude source origin hMesh hMass hDensity hCutoff hCutoff₁ hN h₀ h₁ ht.1
      ω nearby x hAge hClock (hSmall 2 (by decide)) hx
  have hW := shortRangeComparisonKernelWeight_nonneg_sum path left right radius hScale hAmplitude source
    (show t ∈ Icc start last from ⟨h₁.1.trans ht.1,ht.2⟩) ω
  have hN₀ : 0 ≤ N^(-D) := Real.rpow_nonneg (zero_le_one.trans hN) _
  have hB₀ : (1 + K₀) * N^(-D) ≤ E := mul_le_mul_of_nonneg_right
    (show 1 + K₀ ≤ K by unfold K; linarith only [hK₁,hK₂]) hN₀
  have hB₁ : K₁ * N^(-D) ≤ E := mul_le_mul_of_nonneg_right
    (show K₁ ≤ K by unfold K; linarith only [hK₀,hK₂]) hN₀
  have hB₂ : K₂ * N^(-D) ≤ E := mul_le_mul_of_nonneg_right
    (show K₂ ≤ K by unfold K; linarith only [hK₀,hK₁]) hN₀
  constructor
  · intro i hi'
    have hV : |p.diff t ω i| ≤ E := by
      have hNN : 0 ≤ p.weight t ω i := hW.1 i
      have hWabs : |p.weight t ω i| ≤ N^(-D) := (abs_of_nonneg hNN).trans_le (hWeight i hi')
      calc
        _ ≤ |p.weight t ω i| + |p.profile.value t ω (z i)| := abs_sub _ _
        _ ≤ N^(-D) + K₀ * N^(-D) := add_le_add hWabs (hVal (z i) (hSepPoint i hi'))
        _ = (1 + K₀) * N^(-D) := by rw [add_mul,one_mul]
        _ ≤ E := hB₀
    exact ⟨hV,(hGrad (z i) (hSepPoint i hi')).trans hB₁,(hHess (z i) (hSepPoint i hi')).trans hB₂⟩
  · intro i hi' j hAdjacent x hx
    exact (hHess x (hSepSegment i hi' j hAdjacent x hx)).trans hB₂

end LevyProbe
