module

public import Gaussian.ShortRangeComparisonActualResidual
public import Gaussian.ShortRangeComparisonAnnularMask
public import Gaussian.TruncatedCauchyCutoffPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bulk annular defects for the actual sampled cutoff profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The two bulk annular defects use the same cutoff as the time
derivative of the actual comparison profile. -/
theorem shortRangeKernelCauchyComparisonPaths_bulk_annular
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) {left right small large : ℕ} {scale amplitude : ℝ} (source : Fin n)
    (origin : ℝ) {mesh : ℝ} {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t δ M₁ M₂ : ℝ} (h₀ : 0 < s₀) (ht : s₁ ≤ t) (ω : Ω) {i : Fin n}
    (hi : i.val ∈ Icc left right) (hSmall : 0 < small) (hRadius : small ≤ large)
    (hLeft : large ≤ i.val) (hRight : i.val + large < n)
    (hMesh : 0 < mesh) (hRigid₀ : 0 ≤ δ) (hNormalize : scale = (density : ℝ) * mesh)
    (hCutoffLower : (large : ℝ) * mesh ≤ (cutoff : ℝ))
    (hCutoffUpper : (cutoff : ℝ) ≤ (large : ℝ) * mesh + mesh) (hRes : 2 * δ ≤ (small : ℝ) * mesh / 2)
    (hRigid : ∀ j : Fin n, Nat.dist i.val j.val ≤ large → |position t ω j - flatParticleGrid origin mesh j| ≤ δ) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let a := (small : ℝ) * mesh
    let far := shortRangeIndexAnnularInverseGap left right small large (position t ω)
    (∀ x, |p.profile.grad t ω x| ≤ M₁) → (∀ x, |p.profile.hess t ω x| ≤ M₂) →
    |scale * shortRangeGenerator (fun j k => (far j k)^2) (p.value t ω) i - p.timeDeriv t ω i| ≤
      (density : ℝ) * (2 * ((12 * M₁ * (2 * δ) + 3 * M₁ * mesh) / a) + 2 * M₂ * a) +
        2 * (density : ℝ) * M₂ * mesh ∧
    |scale * (∑ j, far i j)| ≤ (density : ℝ) * (4 * (2 * δ) / a) := by
  intro p a far hGrad hHess
  let w := shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ω
  let τ := Real.toNNReal (t - s₁ + s₀)
  let f := p.profile.value t ω
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (by linarith only [ht,h₀])
  have hValue : f = truncatedCauchyGridSmoothing τ density cutoff origin mesh w := by
    funext x
    exact shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source
      origin mesh hDensity hCutoff h₀ ht ω 0 x
  have hGradEq (x : ℝ) : p.profile.grad t ω x = deriv f x := by
    rw [hValue, ← iteratedDeriv_one]
    exact shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source
      origin mesh hDensity hCutoff h₀ ht ω 1 x
  have hHessEq (x : ℝ) : p.profile.hess t ω x = iteratedDeriv 2 f x := by
    rw [hValue]
    exact shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source
      origin mesh hDensity hCutoff h₀ ht ω 2 x
  have hDiff : ContDiff ℝ 2 f := by
    rw [hValue]
    exact (contDiff_truncatedCauchyFiniteSmoothing Finset.univ (flatParticleGrid origin mesh)
      (fun j => mesh * w j) hτ hDensity hCutoff).of_le (by simp)
  have h := shortRangeComparison_actual_annular_comparison hi hSmall hRadius hLeft hRight (position t ω)
    origin hMesh hDensity.le hRigid₀ hNormalize hRes hRigid hDiff
    (fun x => hGradEq x ▸ hGrad x) (fun x => hHessEq x ▸ hHess x)
  have hAge : s₀ ≤ t - s₁ + s₀ := le_add_of_nonneg_left (sub_nonneg.mpr ht)
  have hTime : p.timeDeriv t ω i = truncatedCauchySymmetricGenerator density cutoff f (position t ω i) :=
    truncatedCauchyComparisonProfile_timeDeriv_eq_generator Finset.univ (flatParticleGrid origin mesh)
      (fun ψ j => mesh * shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ψ j)
      hDensity hCutoff h₀ hAge ω (position t ω i)
  have hBoth := abs_truncatedCauchySymmetricGenerator_sub_le_of_cutoffs hDiff hDensity.le
    (by positivity : 0 ≤ (large : ℝ) * mesh) hCutoffLower (position t ω i)
    (fun x _ => hHessEq x ▸ hHess x)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hHess 0)
  have hStrip : 2 * (density : ℝ) * M₂ * ((cutoff : ℝ) - (large : ℝ) * mesh) ≤ 2 * (density : ℝ) * M₂ * mesh :=
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hCutoffUpper)) (by positivity)
  rw [hTime]
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add h.1 (hBoth.trans hStrip)),h.2⟩

/-- For central rows the normalized degree is at most three times the
density times the small mask's physical radius. -/
theorem shortRangeIndexNeighbor_scaled_card_le_bulk {n left right small : ℕ} {i : Fin n}
    (hi : i.val ∈ Icc left right) (hSmall : 0 < small) {scale mesh density : ℝ}
    (hMesh : 0 ≤ mesh) (hDensity : 0 ≤ density) (hNormalize : scale = density * mesh) :
    scale * ((shortRangeIndexNeighbors left right small i).card : ℝ) ≤ 3 * density * ((small : ℝ) * mesh) := by
  have hCard : ((shortRangeIndexNeighbors left right small i).card : ℝ) ≤ 2 * (small : ℝ) + 1 := by
    exact_mod_cast shortRangeIndexNeighbor_card_le_bulk hi
  have hOne : (1 : ℝ) ≤ small := by exact_mod_cast hSmall
  rw [hNormalize]
  calc
    _ ≤ (density * mesh) * (3 * (small : ℝ)) := mul_le_mul_of_nonneg_left
      (hCard.trans (by linarith only [hOne])) (mul_nonneg hDensity hMesh)
    _ = _ := by ring

end LevyProbe
