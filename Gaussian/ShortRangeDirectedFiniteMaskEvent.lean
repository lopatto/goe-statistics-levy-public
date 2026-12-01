module

public import Gaussian.ShortRangeDirectedTailWindows
public import Gaussian.ShortRangeFiniteSpeedCommonEvent

/-! The common directed event for the actual finite family of cutoff kernels. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace LevyProbe

/-- A single Borel sample event carries the actual finite count
cutoff kernels for every selected mask. Its conclusion can be used
directly by the localized Nash and Duhamel analysis. -/
theorem exists_shortRange_directed_mask_family_event
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (P : Measure Ω)
    {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (X : Ω → ShortRangeParticlePath n a b) (left right center core : ℕ)
    (cutoff speed : κ → ℕ) (leakage : κ → ℝ)
    {scale : ℝ} (hScale : 0 ≤ scale)
    (good : Set Ω) (hGood : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hProb : P goodᶜ ≤ ε₀)
    (hMask : ∀ k, ∃ S : Set Ω, MeasurableSet S ∧ P Sᶜ ≤ ε ∧
      ∀ ω ∈ S, ∀ s t : ℝ, (s,t) ∈ shortRangeTimeTriangle a b → t-s ≤ (cutoff k:ℝ)/(n:ℝ) →
        ∀ i j : Fin n,
          ((Nat.dist j.val center ≤ core ∧ 2*speed k < Nat.dist j.val i.val) ∨
            (Nat.dist i.val center ≤ core ∧ 2*speed k < Nat.dist j.val i.val) ∨
            (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
              ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val)))) →
          shortRangeMeasurableParticleKernel left right (cutoff k) scale i j (X ω,(s,t)) ≤ leakage k) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧ P Gᶜ ≤ ε₀+(Fintype.card κ:ℝ≥0∞)*ε ∧
      ∀ ω ∈ G, ∀ k, ShortRangeDirectedTailOn a b (cutoff k) center core (speed k) (leakage k)
        (shortRangeRatePathKernel (shortRangeParticleRatePath left right (cutoff k) scale (X ω))) := by
  let ready (k : κ) (ω : Ω) := ShortRangeDirectedTailOn a b (cutoff k) center core (speed k) (leakage k)
    (shortRangeRatePathKernel (shortRangeParticleRatePath left right (cutoff k) scale (X ω)))
  refine exists_shortRange_common_finiteSpeed_event P good hGood hProb ready ?_
  intro k
  obtain ⟨S,hS,hProb,hKernel⟩ := hMask k
  exact ⟨S,hS,hProb,fun ω hw => shortRange_directedTailOn_of_measurable_entries hn (X ω)
    left right (cutoff k) center core (speed k) hScale (hKernel ω hw)⟩

end LevyProbe
