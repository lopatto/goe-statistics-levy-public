module

public import Gaussian.ShortRangeComparisonExteriorProfile
public import Gaussian.ShortRangeComparisonExteriorKernelMass
public import Gaussian.ShortRangeComparisonExteriorWitnesses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform actual exterior fields from the selected kernel's finite-speed event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 850000

open Set
open scoped NNReal BigOperators

namespace LevyProbe

universe u

/-- On the original central force core, the actual finite kernel's
discarded column tails and flat-grid rigidity supply all exterior
profile fields needed by the drift and the stochastic bracket. -/
theorem exists_shortRangeComparison_actual_exterior_small_of_kernel
    {η W D₁ D : ℝ} (hη : 0 < η) (hW : 0 ≤ W) (hD₁ : 0 ≤ D₁) :
    ∃ K > 0, ∀ {Ω : Type u} {n : ℕ} {last : ℝ}
      (path : Ω → ShortRangeParticlePath n 0 last) (position r : ℝ → Ω → Fin n → ℝ)
      (left right radius coreRadius halfRadius sourceWidth nearRadius separation : ℕ)
      (center source : Fin n) (origin : ℝ) {mesh δ : ℝ}
      (_hMesh : 0 ≤ mesh) (_hMeshN : mesh ≤ W/(n:ℝ))
      {density cutoff : ℝ≥0} (_hDensity : 0 < density) (_hCutoff : 0 < cutoff) (_hCutoff₁ : cutoff ≤ 1)
      {s₀ s₁ t earlyBound lateBound : ℝ} (_hN : 1 ≤ (n:ℝ)) (_h₀ : 0 < s₀)
      (_hs₁ : s₁ ∈ Icc (0:ℝ) last) (_ht : t ∈ Icc s₁ last)
      (_hEarly : 0 ≤ earlyBound) (_hLate : 0 ≤ lateBound) (ω : Ω),
      let coreLeft := center.val-coreRadius
      let coreRight := center.val+coreRadius
      let nearby := shortRangeIndexBlock source nearRadius
      let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right radius (n:ℝ)⁻¹ (path ω))
      let p := shortRangeKernelCauchyComparisonPaths path position r left right radius (n:ℝ)⁻¹ (n:ℝ)
        source origin mesh density cutoff s₀ s₁
      let z := position t ω
      let E := K*(n:ℝ)^(-D)
      left ≤ coreLeft → coreRight ≤ right →
      coreRadius ≤ center.val → center.val+coreRadius < n →
      halfRadius+radius ≤ coreRadius → Nat.dist source.val center.val ≤ sourceWidth →
      sourceWidth+nearRadius+separation ≤ halfRadius →
      Monotone z →
      δ+(n:ℝ)^η*(cutoff:ℝ) ≤ mesh*(separation:ℝ) →
      (∀ i : Fin n, Nat.dist i.val center.val ≤ halfRadius →
        |z i-flatParticleGrid origin mesh i| ≤ δ) →
      (n:ℝ)^(-D₁) ≤ ((density*Real.toNNReal (t-s₁+s₀):ℝ≥0):ℝ) →
      density*Real.toNNReal (t-s₁+s₀) ≤ cutoff →
      W*((n:ℝ)*earlyBound) ≤ (n:ℝ)^(-(D+3*D₁)) →
      (n:ℝ)*lateBound ≤ (n:ℝ)^(-D) →
      (∀ i ∉ nearby, U 0 s₁ i source ≤ earlyBound) →
      (∀ i : Fin n, i.val ∉ Icc coreLeft coreRight → U 0 t i source ≤ lateBound) →
      (∀ i : Fin n, i.val ∉ Icc coreLeft coreRight →
        |p.diff t ω i| ≤ E ∧ |p.grad t ω i| ≤ E ∧ |p.hess t ω i| ≤ E) ∧
      (∀ i : Fin n, i.val ∉ Icc coreLeft coreRight → ∀ j, shortRangeIndexAdjacent left right radius i j →
        ∀ x ∈ uIcc (z i) (z j), |p.profile.hess t ω x| ≤ E) := by
  obtain ⟨K,hK,hExt⟩ := exists_shortRangeKernelCauchyComparisonPaths_exterior_small hη hW hD₁ (D := D)
  refine ⟨K,hK,?_⟩
  intro Ω n last path position r left right radius coreRadius halfRadius sourceWidth nearRadius separation
    center source origin mesh δ hMesh hMeshN density cutoff hDensity hCutoff hCutoff₁
    s₀ s₁ t earlyBound lateBound hN h₀ hs₁ ht hEarly hLate ω
    coreLeft coreRight nearby U p z E hL hR hRankL hRankR hHalf hSrc hSep hOrder hGap hRigid
    hAge hClock hEarlyPower hLatePower hEarlyTail hLateTail
  have hn := zero_lt_one.trans_le hN
  have hNInv := inv_nonneg.mpr hn.le
  have hCore : coreLeft ≤ coreRight := by unfold coreLeft coreRight; omega
  have hMass : mesh*(n:ℝ) ≤ W := by
    have q := mul_le_mul_of_nonneg_right hMeshN hn.le
    exact q.trans_eq (div_mul_cancel₀ _ hn.ne')
  obtain ⟨lo,hi,hLo,hHi,hLow,hHigh⟩ := exists_shortRangeComparison_exterior_witnesses center source
    hRankL hRankR hHalf hSrc hSep z origin hMesh hGap hRigid
  have hEarlyMass := (shortRangeComparison_exterior_weight_mass_le_of_entry_tail path left right radius
    source nearby hs₁ hMesh hMeshN hEarly ω hEarlyTail).2.trans hEarlyPower
  let core : Finset (Fin n) := Finset.univ.filter (fun i => i.val ∈ Icc coreLeft coreRight)
  have hMem (i : Fin n) : i ∈ core ↔ i.val ∈ Icc coreLeft coreRight := by simp [core]
  have hLatePointwise := (shortRangeComparison_exterior_weight_mass_le_of_entry_tail path left right radius
    source core ⟨hs₁.1.trans ht.1,ht.2⟩ hMesh hMeshN hLate ω
    (fun i hi => hLateTail i (fun h => hi ((hMem i).mpr h)))).1
  exact hExt path position r left right radius coreLeft coreRight hNInv hn.le source origin hMesh hMass
    hDensity hCutoff hCutoff₁ hN h₀ hs₁ ht ω nearby lo hi hL hCore hR hLo hHi hOrder hAge hClock hEarlyMass
    (fun i hi => (hLatePointwise i (fun h => hi ((hMem i).mp h))).trans hLatePower) hLow hHigh

end LevyProbe
