module

public import Gaussian.DysonPaddedGOEReferenceLaw
public import Gaussian.LSYDeformedShiftCutoff

/-! The exact native GOE reference is common to the two Fourier comparisons. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The retained GOE start and endpoint, in the order and units used
by the common Fourier amplitude. -/
def lsyFourierNativeReferenceLaw (n : ℕ) (t ρ E : ℝ) (f : ℝ → ℝ) (a : ℝ) :
    Measure ((Fin n → ℝ) × ℝ) :=
  (dysonReferenceGOEEndpointLaw n t).map
    (fun v => ((fun i => (n:ℝ)*ρ*(v.2 i-E)), (∑ i, f (v.1 i))-a))

namespace DysonPaddedPairWindow

/-- Both actual padded comparisons, with different first-start laws and
Brownian sample spaces if needed, have this same transformed reference
law. The first shift has its original starting law and is independent of
the retained GOE endpoint jointly with its own initial shift. -/
theorem hasLaw_indep_lsyFourierNativeCoordinates
    {n : ℕ} {L : Measure (UpperEntries (n+1))} [IsProbabilityMeasure L]
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
    {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow (L.prod (goe (n+1))) Q T center outer gap dysonPaddedMatrixStarts)
    (t : Icc (0:ℝ) (T:ℝ)) (ρ E aX aY : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    let P := (L.prod (goe (n+1))).prod Q
    let ζ (w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n) :=
      shiftSpectralStatistic f w.1.1-aX
    let g (w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n) :=
      ((fun i => ((n+1:ℕ):ℝ)*ρ*(R.nativePath false w t i-E)),shiftSpectralStatistic f w.1.2-aY)
    HasLaw ζ (L.map (fun x => shiftSpectralStatistic f x-aX)) P ∧
      HasLaw g (lsyFourierNativeReferenceLaw (n+1) t.val ρ E f aY) P ∧
      IndepFun ζ g P := by
  intro P ζ g
  let S := UpperEntries (n+1)
  let Ω := (S × S) × DysonPaddedBrownianSamples n
  let X (x : S) := shiftSpectralStatistic f x-aX
  let Y (x : S) := shiftSpectralStatistic f x-aY
  let h (v : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)) :=
    ((fun i => ((n+1:ℕ):ℝ)*ρ*(v.2 i-E)),(∑ i, f (v.1 i))-aY)
  let q (v : ℝ × (Fin (n+1) → ℝ)) :=
    ((fun i => ((n+1:ℕ):ℝ)*ρ*(v.2 i-E)),v.1)
  have hX : Measurable X := (measurable_shiftSpectralStatistic hf).sub_const _
  have hY : Measurable Y := (measurable_shiftSpectralStatistic hf).sub_const _
  have hh : Measurable h :=
    (Measurable.of_eval fun i =>
      (((measurable_pi_apply i).comp measurable_snd).sub_const _).const_mul _).prodMk
      ((Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp measurable_fst)).sub_const _)
  have hq : Measurable q :=
    (Measurable.of_eval fun i =>
      (((measurable_pi_apply i).comp measurable_snd).sub_const _).const_mul _).prodMk measurable_fst
  have hFst : MeasurePreserving (Prod.fst : Ω → S × S) P (L.prod (goe (n+1))) := measurePreserving_fst
  have hStart : MeasurePreserving (Prod.fst : S × S → S) (L.prod (goe (n+1))) L := measurePreserving_fst
  have hZ : HasLaw ζ (L.map X) P := (hasLaw_map hX.aemeasurable).comp (hStart.comp hFst).hasLaw
  have hRef := (hasLaw_map hh.aemeasurable).comp (R.hasLaw_nativeReferenceGOEEndpoint t)
  have he : g = h ∘ (fun w => (ascendingGOEEigenvalue w.1.2,R.nativePath false w t)) := by
    funext w
    change (_,shiftSpectralStatistic f w.1.2-aY) = (_,(∑ i, f (ascendingGOEEigenvalue w.1.2 i))-aY)
    rw [shiftSpectralStatistic_eq_sum_ascending]
  have hg : HasLaw g (lsyFourierNativeReferenceLaw (n+1) t.val ρ E f aY) P := by
    rw [he]
    exact hRef
  have hInd := R.indepFun_firstShift_GOEShift_nativeEndpoint X Y hX hY t
  have hInd' := hInd.comp measurable_id hq
  exact ⟨hZ,hg,hInd'⟩

end DysonPaddedPairWindow

end LevyProbe
