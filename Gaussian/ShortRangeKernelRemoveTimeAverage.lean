module

public import Gaussian.ShortRangeKernel
public import Gaussian.ShortRangeRemoveTimeAverage
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Removing time averaging from a short-range kernel entry. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the kernel composition and
conservation laws turn an averaged near-site comparison into an estimate of
one endpoint entry, as in LSY v4 (3.183)–(3.195). -/
theorem ShortRangeKernelOn.abs_entry_sub_le_of_time_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s T first last : ℝ} (hs : s ∈ Icc a b) (hStart : s ≤ first) (hWindow : first < last)
    (hFinal : T ∈ Icc last b) (row column : ι)
    (nearby : Finset ι) (c : ℝ → ι → ℝ) (envelope : ι → ℝ)
    {ref ε δ τ M M' L : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hEnvelope : ∀ u ∈ Icc first last, ∀ j ∈ nearby, U u T row j ≤ envelope j)
    (hEnvelopeMass : (∑ j ∈ nearby, envelope j) ≤ L)
    (hFarMass : ∀ u ∈ Icc first last, (∑ j ∈ Finset.univ \ nearby, U u T row j) ≤ τ)
    (hCont : ∀ j ∈ nearby, ContinuousOn (fun u => c u j) (Icc first last))
    (hAverage : ∀ j ∈ nearby, (∫ u in first..last, |U s u j column-c u j|)/(last-first) ≤ ε)
    (hNearRef : ∀ u ∈ Icc first last, ∀ j ∈ nearby, |c u j-ref| ≤ δ)
    (hFarValue : ∀ u ∈ Icc first last, ∀ j ∈ Finset.univ \ nearby, |U s u j column| ≤ M)
    (hRef : |ref| ≤ M') :
    |U s T row column-ref| ≤ L*ε+δ+τ*(M+M') := by
  have hWithin : Icc first last ⊆ Icc s b :=
    fun _ hu => ⟨hStart.trans hu.1, hu.2.trans (hFinal.1.trans hFinal.2)⟩
  have hAt (u : ℝ) (hu : u ∈ Icc first last) : u ∈ Icc a b :=
    ⟨hs.1.trans (hWithin hu).1, (hWithin hu).2⟩
  have hEnd (u : ℝ) (hu : u ∈ Icc first last) : T ∈ Icc u b :=
    ⟨hu.2.trans hFinal.1, hFinal.2⟩
  refine abs_constant_stochastic_average_sub_le Finset.univ nearby (Finset.subset_univ nearby)
    (fun u j => U u T row j) (fun u j => U s u j column) c envelope hWindow hε hδ hM hM'
    ?_ ?_ ?_ hEnvelope hEnvelopeMass hFarMass ?_ hAverage hNearRef hFarValue hRef
  · intro u hu
    exact hU.sum_row hSym hRate (hAt u hu) (hEnd u hu) row
  · intro u hu j _
    exact hU.nonneg hSym hRate (hAt u hu) (hEnd u hu) row j
  · intro u hu
    have h := hU.comp hSym hRate hs (hWithin hu) (hEnd u hu)
    simpa only [Matrix.mul_apply] using congrFun₂ h row column
  · intro j hj
    have hKernel : ContinuousOn (fun u => U s u j column) (Icc first last) := by
      intro u hu
      exact ((hasDerivWithinAt_pi.mp (hU.solution s hs column u (hWithin hu))) j).continuousWithinAt.mono hWithin
    have h := (hKernel.sub (hCont j hj)).abs
    rw [← uIcc_of_le hWindow.le] at h
    exact h.intervalIntegrable

end LevyProbe
