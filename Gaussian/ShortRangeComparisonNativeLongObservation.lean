module

public import Gaussian.ShortRangeComparisonNativeMass
public import Gaussian.ShortRangeComparisonNativeProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Mass and sampled-profile replacement on the same long observation window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set
open scoped NNReal

namespace LevyProbe

universe u

/-- The two deterministic comparison errors at a long observation
have common physical inputs. Both use the actual early source column,
with the same grid, width and observation age. -/
theorem exists_shortRangeComparison_native_long_observation
    {ρlo ρhi rigidConstant peakConstant tailConstant η : ℝ}
    (hρlo : 0 < ρlo) (hρhi : 0 ≤ ρhi) (hRigidC : 0 ≤ rigidConstant)
    (hPeakC : 0 ≤ peakConstant) (hTailC : 0 ≤ tailConstant) (hη : 0 < η) :
    ∃ Kmass > 0, ∃ Kprofile > 0,
      ∀ {Ω : Type u} {n : ℕ} {last : ℝ}
        (path : Ω → ShortRangeParticlePath n 0 last) (position r : ℝ → Ω → Fin n → ℝ)
        (left right ell : ℕ) (_hEll : 16 ≤ ell) (i a : Fin n) (_hNear : Nat.dist i.val a.val ≤ ell/5)
        (origin : ℝ) {mesh δ : ℝ} (_hδ : 0 ≤ δ)
        {ρ cutoff : ℝ≥0} (_hρ : 0 < ρ) (_hCutoff : 0 < cutoff)
        (_hLo : ρlo ≤ (ρ:ℝ)) (_hHi : (ρ:ℝ) ≤ ρhi) (_hMesh : mesh = ((n:ℝ)*(ρ:ℝ))⁻¹)
        {s₀ first s t t₁ R : ℝ} (_hN : 1 ≤ (n:ℝ)) (_hSize : 2*Real.pi*ρhi ≤ (n:ℝ))
        (_h₀ : 0 < s₀) (_h₀₁ : s₀ ≤ first) (_hFirst : (n:ℝ)⁻¹ ≤ first)
        (_ht₁ : 0 < t₁) (_ht₁₁ : t₁ ≤ 1) (_hCount : 1 ≤ (n:ℝ)*t₁)
        (_hs : s ∈ Icc first (2*first)) (_ht : t ∈ Icc (t₁/2) (2*t₁))
        (_hST : s ≤ t) (_hLast : 2*t₁ ≤ last)
        (_hAgeL : t₁/4 ≤ t-s+s₀) (_hAgeU : t-s+s₀ ≤ t)
        (_hWidth : s ≤ Real.pi*ρlo*(t₁/4)) (_hClock : (ρ:ℝ)*(2*t₁) ≤ (cutoff:ℝ))
        (_hExp : Real.exp ((2*(t-s+s₀)*(ρ:ℝ)-R)/(cutoff:ℝ)) ≤ (n:ℝ)⁻¹)
        (_hSmall : δ ≤ Real.pi*(ρ:ℝ)*(t-s+s₀))
        (ω : Ω) (_hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
        (_hPosition : ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t),
        let N := (n:ℝ)
        let G := N^η
        let threshold := G^3
        let block := shortRangeIndexBlock i (ell/2)
        let p := shortRangeKernelCauchyComparisonPaths path position r left right ell N⁻¹ N a origin mesh ρ cutoff s₀ s
        let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell N⁻¹ (path ω))
        let ζ := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) ρ cutoff
          (flatParticleGrid origin mesh i-flatParticleGrid origin mesh a)
        δ ≤ rigidConstant*G/N →
        (∀ j ∈ block, |position t ω j-flatParticleGrid origin mesh j| ≤ δ) →
        (∀ j ∈ shortRangeIndexBlock a (ell/8), R < flatParticleGrid origin mesh j-origin ∧
          R < origin+N*mesh-flatParticleGrid origin mesh j) →
        threshold*(N*s) ≤ ((ell/8:ℕ):ℝ) → threshold*(N*t) ≤ ((ell/8:ℕ):ℝ) →
        (∀ j, U 0 s j a ≤ peakConstant*G^2/(N*s)) →
        (∀ j, threshold*(N*s) < (Nat.dist j.val a.val:ℝ) → U 0 s j a ≤ tailConstant*(N*s)/(Nat.dist j.val a.val:ℝ)^2) →
        (∀ j, threshold*(N*t) < (Nat.dist j.val a.val:ℝ) → U 0 t j a ≤ tailConstant*(N*t)/(Nat.dist j.val a.val:ℝ)^2) →
        |N⁻¹*((∑ j ∈ block, p.weight t ω j)-(∑ j ∈ block, p.value t ω j))| ≤
          Kmass*G*((N*t₁)/(ell:ℝ)+(N*t₁)⁻¹) ∧
        |N⁻¹*p.value t ω i-ζ| ≤ Kprofile*G^9*((2*first)/t₁)/(N*t₁) := by
  obtain ⟨Kmass,hKmass,hMass⟩ := exists_shortRangeComparison_actual_native_mass_bound
    (ρhi := ρhi) hρlo hRigidC hTailC
  obtain ⟨Kprofile,hKprofile,hProfile⟩ := exists_shortRangeComparison_actual_native_profile_bound
    hρlo hρhi hPeakC hTailC hRigidC hη
  refine ⟨Kmass,hKmass,Kprofile,hKprofile,?_⟩
  intro Ω n last path position r left right ell hEll i a hNear origin mesh δ hδ ρ cutoff hρ hCutoff hLo hHi hMesh
    s₀ first s t t₁ R hN hSize h₀ h₀₁ hFirst ht₁ ht₁₁ hCount hs ht hST hLast hAgeL hAgeU hWidth hClock hExp
    hSmall ω hDistinct hPosition N G threshold block p U ζ hδSize hRigid hGrid hThreshS hThreshT hPeak hFarS hFarT
  have hn := zero_lt_one.trans_le hN
  have hG : 1 ≤ G := Real.one_le_rpow hN hη.le
  have hS₀ := h₀.trans_le (h₀₁.trans hs.1)
  have htLast : t ≤ last := ht.2.trans hLast
  have hsLast : s ∈ Icc (0:ℝ) last := ⟨hS₀.le,hST.trans htLast⟩
  have hLocalClock := (mul_le_mul_of_nonneg_left (hAgeU.trans ht.2) (show 0 ≤ (ρ:ℝ) from hρ.le)).trans hClock
  have hMass' := hMass path position r left right ell hEll i a hNear origin hδ hG hδSize
    hρ hCutoff hLo hHi hMesh h₀ hsLast ⟨hST,htLast⟩ ht₁ ht₁₁ hCount hAgeL (hAgeU.trans ht.2)
    (hST.trans ht.2) ht.2 hLocalClock hExp hSmall ω hDistinct hPosition
    hRigid hGrid hThreshS hThreshT hFarS hFarT
  have hObserver : i ∈ block := by
    simp only [block,shortRangeIndexBlock,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist_self,zero_le]
  refine ⟨hMass',?_⟩
  have hP := hProfile path position r left right ell a i origin hδ hρ hCutoff hLo hHi hMesh hN hSize
    h₀ (h₀₁.trans hs.1) hsLast hST ht₁ ht₁₁ (hFirst.trans hs.1) hWidth hAgeL ht.2 hClock
    (show 0 ≤ threshold by unfold threshold; positivity) ω le_rfl hδSize (hRigid i hObserver) hPeak hFarS
  refine hP.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs.2 ht₁.le) (by positivity)

end LevyProbe
