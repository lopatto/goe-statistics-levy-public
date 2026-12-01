module

public import Gaussian.ShortRangeComparisonActualNearTaylor
public import Gaussian.ShortRangeComparisonFarDerivatives
public import Gaussian.ShortRangeComparisonCauchyObservables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single spatial curvature envelope for the actual sampled process. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- A summable Cauchy curvature envelope in the core and a constant
exterior bound together control all actual near edges and the core
Itô Hessian weight. The exterior hypothesis is needed on each entire
near-edge segment, including edges in the exterior cliques. -/
theorem shortRangeKernelCauchyComparisonPaths_curvature
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) {left right small large : ℕ}
    {scale amplitude : ℝ} (hScale : 0 ≤ scale) (hAmplitude : 0 ≤ amplitude)
    (source : Fin n) (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ t δ B : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc start last) (ht : s₁ ≤ t) (hB : 0 ≤ B)
    (hWidth : (small : ℝ) * mesh + 2 * δ ≤ Real.pi * (density : ℝ) * (t - s₁ + s₀))
    (ω : Ω) (core : Finset (Fin n)) (hCore : ∀ i ∈ core, i.val ∈ Icc left right)
    (hRigid : ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ small →
      |position t ω j - flatParticleGrid origin mesh j| ≤ δ) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let z := position t ω
    let w := shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ω
    let C (i : Fin n) := if i ∈ core then
      shortRangeComparisonCauchyCurvature (Real.toNNReal (t - s₁ + s₀)) density cutoff origin mesh w (z i) else B
    let near := shortRangeIndexInverseGap left right small z
    (∀ i ∉ core, ∀ j, near i j ≠ 0 → ∀ u ∈ uIcc (z i) (z j), |p.profile.hess t ω u| ≤ B) →
    (∀ i, 0 ≤ C i) ∧ (∀ i ∈ core, |p.hess t ω i| ≤ C i) ∧
    (∀ i j, near i j ≠ 0 →
      |(p.grad t ω i - p.grad t ω j) * near i j| ≤ C i ∧
      |p.value t ω j - p.value t ω i + p.grad t ω i * (z i - z j)| ≤ C i * (z i - z j)^2) := by
  intro p z w C near hExterior
  let τ := Real.toNNReal (t - s₁ + s₀)
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (by linarith only [ht,h₀])
  have hW := (shortRangeComparisonKernelWeight_nonneg_sum path left right large hScale hAmplitude source hs₁ ω).1
  have hγ : 0 < Real.toNNReal (Real.pi * (density : ℝ) * (τ : ℝ)) := Real.toNNReal_pos.mpr (by positivity)
  constructor
  · intro i
    by_cases hi : i ∈ core
    · simp only [C,ite_eq_left hi,shortRangeComparisonCauchyCurvature]
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hMesh (hW j)) ((cauchyPDF_pos 0 hγ.ne' _).le)
    · simpa only [C,ite_eq_right hi] using hB
  constructor
  · intro i hi
    have hH : p.hess t ω i = iteratedDeriv 2 (truncatedCauchyGridSmoothing τ density cutoff origin mesh w) (z i) :=
      shortRangeKernelCauchyComparisonProfile_spatialPartial_eq path left right large scale amplitude source
        origin mesh hDensity hCutoff h₀ ht ω 2 (z i)
    rw [hH]
    simpa only [C,ite_eq_left hi] using abs_iteratedDeriv_two_truncatedCauchyGridSmoothing_le_curvature hτ hDensity hCutoff
      origin hMesh w hW (show |z i - z i| ≤ Real.pi * (density : ℝ) * (τ : ℝ) by rw [sub_self,abs_zero]; positivity)
  · intro i j hGap
    by_cases hi : i ∈ core
    · simp only [C,ite_eq_left hi]
      exact (shortRangeKernelCauchyComparisonProfile_nearTaylor_of_bulk path hScale hAmplitude source origin hMesh
          hDensity hCutoff h₀ hs₁ ht hWidth ω z (hCore i hi) hGap (hRigid i hi)).2
    · simp only [C,ite_eq_right hi]
      exact shortRangeKernelCauchyComparisonProfile_nearTaylor_of_segment path scale amplitude source origin mesh
          hDensity hCutoff h₀ hB ω z hGap (hExterior i hi j hGap)

end LevyProbe
