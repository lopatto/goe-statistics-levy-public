module

public import Gaussian.ShortRangeKernelTimeShift

/-! Transfer exact later-window crossing events back to the unshifted selected kernel. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal

namespace LevyProbe

/-- The whole-window entry crossing event has the same probability for the original
kernel and its adapted recentered representative, with no exceptional times. -/
theorem measure_shortRangeAnchoredColumn_crossing_eq_of_later {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {q U T : ℝ≥0}
    (hqU : q+U ≤ T) (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (X : Ω → DysonWindowPath n T) (hX : ∀ᵐ w ∂P, X w ∈ shortRangeDistinctParticlePaths n 0 T)
    (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (Y : Ω → DysonWindowPath n U)
    (hY : ∀ᵐ w ∂P, Y w = dysonWindowLater hqU (X w-dysonWindowCommonRate n (center w)))
    (source target : Fin n) (G : ℝ → Set Ω) (δ : ℝ) :
    P {w | (∀ t ∈ Icc (0:ℝ) U, w ∈ G t) ∧ ∃ t ∈ Icc (0:ℝ) U,
      δ < |shortRangeMeasurableParticleKernel left right radius scale target source
        (X w,((q:ℝ),t+(q:ℝ)))|} =
    P {w | (∀ t ∈ Icc (0:ℝ) U, w ∈ G t) ∧ ∃ t ∈ Icc (0:ℝ) U,
      δ < |shortRangeAnchoredColumn Y left right radius scale source t w target|} := by
  apply measure_congr
  filter_upwards [hX,hY] with w hw hYw
  have hEq (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) :
      shortRangeAnchoredColumn Y left right radius scale source t w target =
        shortRangeMeasurableParticleKernel left right radius scale target source (X w,((q:ℝ),t+(q:ℝ))) := by
    unfold shortRangeAnchoredColumn shortRangeComparisonKernelWeight
    rw [hYw]
    exact shortRangeAnchoredColumn_later_eq hqU left right radius hScale (X w) hw (center w) target source t ht
  constructor
  · rintro ⟨hG,t,ht,hFar⟩
    exact ⟨hG,t,ht,by rwa [hEq t ht]⟩
  · rintro ⟨hG,t,ht,hFar⟩
    exact ⟨hG,t,ht,by rwa [← hEq t ht]⟩

end LevyProbe
