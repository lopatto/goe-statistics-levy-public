module

public import Gaussian.ShortRangeCutoffEndpointSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform endpoint removal inside one long comparison window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the short semigroup interval can
lie anywhere inside a common long averaged window. This makes the
endpoint comparison simultaneous in the final time, given the row
envelopes. -/
theorem ShortRangeKernelOn.abs_entry_sub_cutoffDensity_le_of_sq_average_on_window
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s T first last averageStart averageEnd : ℝ} (hs : s ∈ Icc a b) (hStart : s < first)
    (hWindow : first < last) (hAverageStart : averageStart ≤ first) (hAverageEnd : last ≤ averageEnd)
    (hFinal : T ∈ Icc last b) (row column : ι) (position : ι → ℝ)
    (nearby : Finset ι) (envelope : ι → ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoffWindow : T - s ≤ (cutoff : ℝ))
    {mesh radius avgSq τ M M' L : ℝ} (hMesh : 0 ≤ mesh) (hRadius : 0 ≤ radius)
    (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hEnvelope : ∀ u ∈ Icc first last, ∀ j ∈ nearby, U u T row j ≤ envelope j)
    (hEnvelopeMass : (∑ j ∈ nearby, envelope j) ≤ L)
    (hFarMass : ∀ u ∈ Icc first last, (∑ j ∈ Finset.univ \ nearby, U u T row j) ≤ τ)
    (hSqInt : ∀ j ∈ nearby, IntervalIntegrable (fun u => (U s u j column - mesh *
      truncatedCauchyLebesgueDensity (Real.toNNReal (u - s)) density cutoff
        (position j - position column))^2) volume averageStart averageEnd)
    (hAverage : ∀ j ∈ nearby, (∫ u in averageStart..averageEnd, (U s u j column - mesh *
      truncatedCauchyLebesgueDensity (Real.toNNReal (u - s)) density cutoff
        (position j - position column))^2) / (averageEnd - averageStart) ≤ avgSq)
    (hPosition : ∀ j ∈ nearby, |position j - position row| ≤ radius)
    (hFarValue : ∀ u ∈ Icc first last, ∀ j ∈ Finset.univ \ nearby, |U s u j column| ≤ M)
    (hRef : |mesh * truncatedCauchyLebesgueDensity (Real.toNNReal (T - s)) density cutoff
      (position row - position column)| ≤ M') :
    let C := (truncatedCauchyTimeDerivativeConstant density +
      6 * Real.exp (2 * (density : ℝ) * (Real.pi + 1)) * Real.pi⁻¹) / (Real.pi * (density : ℝ))^2
    |U s T row column - mesh * truncatedCauchyLebesgueDensity (Real.toNNReal (T - s)) density cutoff
      (position row - position column)| ≤
      L * Real.sqrt (((averageEnd - averageStart) / (last - first)) * avgSq) +
        mesh * C * ((T - first) + radius) / (first - s)^2 + τ * (M + M') := by
  intro C
  let F (u : ℝ) (j : ι) := (U s u j column - mesh *
    truncatedCauchyLebesgueDensity (Real.toNNReal (u - s)) density cutoff (position j - position column))^2
  let avgSq' := ((averageEnd - averageStart) / (averageEnd - first)) * avgSq
  have hFE : first < averageEnd := hWindow.trans_le hAverageEnd
  have hAE : averageStart < averageEnd := hAverageStart.trans_lt hFE
  have hInt (j : ι) (hj : j ∈ nearby) : IntervalIntegrable (fun u => F u j) volume first averageEnd :=
    (hSqInt j hj).mono (by rw [uIcc_of_le hFE.le,uIcc_of_le hAE.le]; exact Icc_subset_Icc_left hAverageStart) le_rfl
  have hAvg (j : ι) (hj : j ∈ nearby) : (∫ u in first..averageEnd, F u j) / (averageEnd - first) ≤ avgSq' := by
    have hRestrict := intervalIntegral.integral_mono_interval hAverageStart hFE.le le_rfl
      (Eventually.of_forall fun t => sq_nonneg _) (hSqInt j hj)
    have hFull := (div_le_iff₀ (sub_pos.mpr hAE)).mp (hAverage j hj)
    refine (div_le_div_of_nonneg_right (hRestrict.trans hFull) (sub_nonneg.mpr hFE.le)).trans_eq ?_
    unfold avgSq'
    field_simp [sub_ne_zero.mpr hFE.ne']
  have h := hU.abs_entry_sub_cutoffDensity_le_of_sq_average hSym hRate hs hStart hWindow hAverageEnd hFinal row column
    position nearby envelope hDensity hCutoffWindow hMesh hRadius hM hM' hEnvelope hEnvelopeMass hFarMass hInt hAvg
    hPosition hFarValue hRef
  refine h.trans_eq ?_
  have hEq : ((averageEnd - first) / (last - first)) * avgSq' =
      ((averageEnd - averageStart) / (last - first)) * avgSq := by
    unfold avgSq'
    field_simp [sub_ne_zero.mpr hWindow.ne',sub_ne_zero.mpr hFE.ne']
  rw [hEq]

end LevyProbe
