module

public import Gaussian.ShortRangeComparisonNativeGood
public import Gaussian.ShortRangeComparisonAnalysisWindow

/-! Exact restriction of all native comparison fields and cutoff entries. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace LevyProbe

/-- Restricting to the analysis clock retains the native sample data.
The directed tail estimates for the large and small masks still refer
to the same entries of the original particle flow. -/
theorem ShortRangeComparisonNativeGood.restrict
    {n : ℕ} {b T : ℝ≥0} (hb : b ≤ T) {X : DysonWindowPath n T}
    {r force reference r' force' : ℝ → Fin n → ℝ}
    {left right center : Fin n} {outerLeft outerRight : ℕ}
    {ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat : ℝ}
    (h : ShortRangeComparisonNativeGood X r force reference left right center outerLeft outerRight
      ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat)
    (hr : ∀ t ∈ Icc (0:ℝ) (b:ℝ), r' t = r t)
    (hForce : ∀ t ∈ Icc (0:ℝ) (b:ℝ), force' t = force t) :
    ShortRangeComparisonNativeGood (restrictDysonWindowPath (NNReal.coe_le_coe.mpr hb) X) r' force' reference
      left right center outerLeft outerRight ω₁ ωℓ ωA ε₂ η ρ floor cap rigidWide rigidFlat := by
  let hT : (b:ℝ) ≤ T := NNReal.coe_le_coe.mpr hb
  let x := restrictDysonWindowPath hT X
  let incl (t : Icc (0:ℝ) (b:ℝ)) : Icc (0:ℝ) (T:ℝ) := ⟨t.val,Icc_subset_Icc_right hT t.property⟩
  have hScale : 0 ≤ (n:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hTail {radius core speed : ℕ} {q : ℝ}
      (hTail : ShortRangeDirectedTailOn 0 (T:ℝ) radius center.val core speed q
        (shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val radius (n:ℝ)⁻¹ X))) :
      ShortRangeDirectedTailOn 0 (b:ℝ) radius center.val core speed q
        (shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val radius (n:ℝ)⁻¹ x)) := by
    intro s t hst hLen i j hChoice
    have hs : s ∈ Icc 0 (b:ℝ) := ⟨hst.1,hst.2.1.trans hst.2.2⟩
    have ht : t ∈ Icc s (b:ℝ) := hst.2
    rw [← shortRange_selected_kernel_eq_analysis_window hb X h.distinct left.val right.val radius hScale hs ht i j]
    exact hTail s t ⟨hst.1,hst.2.1,hst.2.2.trans hT⟩ hLen i j hChoice
  refine ⟨fun t => h.distinct (incl t),fun t => h.order (incl t),?_,
    fun t => h.wideRigid (incl t),fun t => h.flatRigid (incl t),fun t => h.outerRigid (incl t),
    fun t => h.spacing (incl t),?_,?_,?_,hTail h.largeTail,fun k => hTail (h.smallTail k)⟩
  · intro i
    refine ((h.driftContinuous i).mono (Icc_subset_Icc_right hT)).congr ?_
    intro t ht
    exact congrFun (hr t ht) i
  · intro t i
    rw [hr t t.property,hForce t t.property]
    exact h.drift (incl t) i
  · intro t i hi
    rw [hForce t t.property]
    exact h.forceCore (incl t) i hi
  · intro t i
    rw [hForce t t.property]
    exact h.forceBound (incl t) i

end LevyProbe
