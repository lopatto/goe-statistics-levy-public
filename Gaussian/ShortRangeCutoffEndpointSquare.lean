module

public import Gaussian.ShortRangeCutoffEndpoint
public import Gaussian.ShortRangeAverageRestriction

/-! The endpoint kernel comparison starting from the quadratic time window.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the quadratic homogenization estimate
on the long observation window gives the pointwise cutoff-kernel
comparison at the endpoint, with the window-length factor from (3.181). -/
theorem ShortRangeKernelOn.abs_entry_sub_cutoffDensity_le_of_sq_average
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s T first last averageEnd : ℝ} (hs : s ∈ Icc a b) (hStart : s < first) (hWindow : first < last)
    (hAverageEnd : last ≤ averageEnd) (hFinal : T ∈ Icc last b) (row column : ι) (position : ι → ℝ)
    (nearby : Finset ι) (envelope : ι → ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoffWindow : T-s ≤ (cutoff : ℝ))
    {mesh radius avgSq τ M M' L : ℝ} (hMesh : 0 ≤ mesh) (hRadius : 0 ≤ radius)
    (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hEnvelope : ∀ u ∈ Icc first last, ∀ j ∈ nearby, U u T row j ≤ envelope j)
    (hEnvelopeMass : (∑ j ∈ nearby, envelope j) ≤ L)
    (hFarMass : ∀ u ∈ Icc first last, (∑ j ∈ Finset.univ \ nearby, U u T row j) ≤ τ)
    (hSqInt : ∀ j ∈ nearby, IntervalIntegrable (fun u => (U s u j column-mesh*
      truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff
        (position j-position column))^2) volume first averageEnd)
    (hAverage : ∀ j ∈ nearby, (∫ u in first..averageEnd, (U s u j column-mesh*
      truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff
        (position j-position column))^2)/(averageEnd-first) ≤ avgSq)
    (hPosition : ∀ j ∈ nearby, |position j-position row| ≤ radius)
    (hFarValue : ∀ u ∈ Icc first last, ∀ j ∈ Finset.univ \ nearby, |U s u j column| ≤ M)
    (hRef : |mesh*truncatedCauchyLebesgueDensity (Real.toNNReal (T-s)) density cutoff
      (position row-position column)| ≤ M') :
    let C := (truncatedCauchyTimeDerivativeConstant density +
      6*Real.exp (2*(density : ℝ)*(Real.pi+1))*Real.pi⁻¹)/(Real.pi*(density : ℝ))^2
    |U s T row column-mesh*truncatedCauchyLebesgueDensity (Real.toNNReal (T-s)) density cutoff
      (position row-position column)| ≤
      L*Real.sqrt (((averageEnd-first)/(last-first))*avgSq)+mesh*C*((T-first)+radius)/(first-s)^2+τ*(M+M') := by
  let ε := Real.sqrt (((averageEnd-first)/(last-first))*avgSq)
  have hDepth : 0 < T-s := sub_pos.mpr (hStart.trans_le (hWindow.le.trans hFinal.1))
  have hCutoff : 0 < cutoff := hDepth.trans_le hCutoffWindow
  have hL1 (j : ι) (hj : j ∈ nearby) :
      (∫ u in first..last, |U s u j column-mesh*
        truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff
          (position j-position column)|)/(last-first) ≤ ε := by
    let f (u : ℝ) := U s u j column-mesh*
      truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff (position j-position column)
    have hUcont : ContinuousOn (fun u => U s u j column) (Icc first last) :=
      ((continuous_apply j).comp_continuousOn (hU.solution s hs column).continuousOn).mono
        (Icc_subset_Icc hStart.le (hFinal.1.trans hFinal.2))
    have hPcont : ContinuousOn (fun u => truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff
        (position j-position column)) (Icc first last) := by
      intro u hu
      have hElapsed : 0 < u-s := sub_pos.mpr (hStart.trans_le hu.1)
      have h := (hasDerivAt_truncatedCauchyLebesgueDensity hElapsed hDensity hCutoff
        (position j-position column)).comp u ((hasDerivAt_id u).sub_const s)
      exact h.continuousAt.continuousWithinAt
    have hf : ContinuousOn f (Icc first last) := by
      unfold f
      exact hUcont.sub (hPcont.const_mul mesh)
    exact intervalAverage_abs_le_sqrt_of_longer_intervalAverage_sq le_rfl hWindow hAverageEnd f
      (ContinuousOn.intervalIntegrable_of_Icc hWindow.le hf.abs) (hSqInt j hj) (hAverage j hj)
  exact hU.abs_entry_sub_cutoffDensity_le_of_time_average hSym hRate hs hStart hWindow hFinal row column position
    nearby envelope hDensity hCutoffWindow hMesh hRadius (Real.sqrt_nonneg _) hM hM'
    hEnvelope hEnvelopeMass hFarMass hL1 hPosition hFarValue hRef

end LevyProbe
