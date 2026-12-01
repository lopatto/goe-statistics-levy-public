module

public import Gaussian.ShortRangeKernelCrossingTransfer

/-! The original uniform good event supplies the safe paths for an anchored crossing. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal

namespace LevyProbe

/-- An anchored bound transfers to the original selected kernel on the original
regularity event as soon as its paths satisfy all the stopping inequalities. -/
theorem measure_shortRange_originalGoodCrossing_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {q U T : ℝ≥0}
    (hqU : q+U ≤ T) (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (X : Ω → DysonWindowPath n T) (hX : ∀ᵐ w ∂P, X w ∈ shortRangeDistinctParticlePaths n 0 T)
    (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (Y : Ω → DysonWindowPath n U)
    (hY : ∀ᵐ w ∂P, Y w = dysonWindowLater hqU (X w-dysonWindowCommonRate n (center w)))
    (source target : Fin n) (good : Set Ω) (G : ℝ → Set Ω)
    (hG : ∀ᵐ w ∂P, w ∈ good → ∀ s ∈ Icc (0:ℝ) U, w ∈ G s)
    {δ : ℝ} {ε : ℝ≥0∞}
    (hTail : P {w | (∀ t ∈ Icc (0:ℝ) U, w ∈ G t) ∧ ∃ t ∈ Icc (0:ℝ) U,
      δ < |shortRangeAnchoredColumn Y left right radius scale source t w target|} ≤ ε) :
    P (good ∩ {w | ∃ t ∈ Icc (q:ℝ) ((q:ℝ)+(U:ℝ)),
      δ < |shortRangeMeasurableParticleKernel left right radius scale target source (X w,((q:ℝ),t))|}) ≤ ε := by
  let event : Set Ω := {w | (∀ t ∈ Icc (0:ℝ) U, w ∈ G t) ∧ ∃ t ∈ Icc (0:ℝ) U,
    δ < |shortRangeMeasurableParticleKernel left right radius scale target source (X w,((q:ℝ),t+(q:ℝ)))|}
  have hSub : ∀ᵐ w ∂P, w ∈ (good ∩ {w | ∃ t ∈ Icc (q:ℝ) ((q:ℝ)+(U:ℝ)),
      δ < |shortRangeMeasurableParticleKernel left right radius scale target source (X w,((q:ℝ),t))|}) →
      w ∈ event := by
    filter_upwards [hG] with w hw
    rintro ⟨hGood,t,ht,hLarge⟩
    refine ⟨hw hGood,t-(q:ℝ),⟨by linarith only [ht.1],by linarith only [ht.2]⟩,?_⟩
    rwa [sub_add_cancel]
  have hEq := measure_shortRangeAnchoredColumn_crossing_eq_of_later hqU left right radius hScale
    X hX center Y hY source target G δ
  exact (measure_mono_ae hSub).trans (hEq.trans_le hTail)

end LevyProbe
