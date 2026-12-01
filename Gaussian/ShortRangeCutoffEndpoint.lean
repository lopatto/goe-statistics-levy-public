module

public import Gaussian.ShortRangeKernelRemoveTimeAverage
public import Gaussian.TruncatedCauchySpacetimeReplacement

/-! Endpoint replacement by the sampled cutoff heat kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: a near-site time-averaged heat-kernel
comparison propagates to one endpoint entry by the kernel composition law.
The near-site reference error is the time plus spatial displacement over
the smallest squared elapsed time, as in LSY v4 (3.183)–(3.195). -/
theorem ShortRangeKernelOn.abs_entry_sub_cutoffDensity_le_of_time_average
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s T first last : ℝ} (hs : s ∈ Icc a b) (hStart : s < first) (hWindow : first < last)
    (hFinal : T ∈ Icc last b) (row column : ι) (position : ι → ℝ)
    (nearby : Finset ι) (envelope : ι → ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoffWindow : T-s ≤ (cutoff : ℝ))
    {mesh radius ε τ M M' L : ℝ} (hMesh : 0 ≤ mesh) (hRadius : 0 ≤ radius)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hEnvelope : ∀ u ∈ Icc first last, ∀ j ∈ nearby, U u T row j ≤ envelope j)
    (hEnvelopeMass : (∑ j ∈ nearby, envelope j) ≤ L)
    (hFarMass : ∀ u ∈ Icc first last, (∑ j ∈ Finset.univ \ nearby, U u T row j) ≤ τ)
    (hAverage : ∀ j ∈ nearby, (∫ u in first..last, |U s u j column-mesh*
      truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff
        (position j-position column)|)/(last-first) ≤ ε)
    (hPosition : ∀ j ∈ nearby, |position j-position row| ≤ radius)
    (hFarValue : ∀ u ∈ Icc first last, ∀ j ∈ Finset.univ \ nearby, |U s u j column| ≤ M)
    (hRef : |mesh*truncatedCauchyLebesgueDensity (Real.toNNReal (T-s)) density cutoff
      (position row-position column)| ≤ M') :
    let C := (truncatedCauchyTimeDerivativeConstant density +
      6*Real.exp (2*(density : ℝ)*(Real.pi+1))*Real.pi⁻¹)/(Real.pi*(density : ℝ))^2
    |U s T row column-mesh*truncatedCauchyLebesgueDensity (Real.toNNReal (T-s)) density cutoff
      (position row-position column)| ≤
      L*ε+mesh*C*((T-first)+radius)/(first-s)^2+τ*(M+M') := by
  let C := (truncatedCauchyTimeDerivativeConstant density +
    6*Real.exp (2*(density : ℝ)*(Real.pi+1))*Real.pi⁻¹)/(Real.pi*(density : ℝ))^2
  let D := mesh*C*((T-first)+radius)/(first-s)^2
  let c (u : ℝ) (j : ι) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff
    (position j-position column)
  let ref := c T row
  have hFirstFinal : first ≤ T := hWindow.le.trans hFinal.1
  have hFirstElapsed : 0 < first-s := sub_pos.mpr hStart
  have hT : 0 < T-s := sub_pos.mpr (hStart.trans_le hFirstFinal)
  have hCutoff : 0 < cutoff := hT.trans_le hCutoffWindow
  have hTCoe : (Real.toNNReal (T-s) : ℝ) = T-s := Real.coe_toNNReal _ hT.le
  have hTNN : Real.toNNReal (T-s) ≤ cutoff := NNReal.coe_le_coe.mp (hTCoe.trans_le hCutoffWindow)
  have hC : 0 ≤ C := by
    have h := truncatedCauchyTimeDerivativeConstant_nonneg density
    dsimp only [C]
    positivity
  have hFinalDiff : 0 ≤ T-first := sub_nonneg.mpr hFirstFinal
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hElapsed (u : ℝ) (hu : u ∈ Icc first last) : 0 < u-s := sub_pos.mpr (hStart.trans_le hu.1)
  have hCont (j : ι) (_ : j ∈ nearby) : ContinuousOn (fun u => c u j) (Icc first last) := by
    intro u hu
    have h := hasDerivAt_truncatedCauchyLebesgueDensity (hElapsed u hu) hDensity hCutoff
      (position j-position column)
    have hShift := (h.comp u ((hasDerivAt_id u).sub_const s)).continuousAt
    have hDensityCont : ContinuousAt (fun v : ℝ =>
        truncatedCauchyLebesgueDensity (Real.toNNReal (v-s)) density cutoff (position j-position column)) u :=
      by simpa only [Function.comp_def, id_eq] using hShift
    exact (continuousAt_const.mul hDensityCont).continuousWithinAt
  have hNearRef (u : ℝ) (hu : u ∈ Icc first last) (j : ι) (hj : j ∈ nearby) : |c u j-ref| ≤ D := by
    have huPos := hElapsed u hu
    have huNN : 0 < Real.toNNReal (u-s) := Real.toNNReal_pos.mpr huPos
    have huCoe : (Real.toNNReal (u-s) : ℝ) = u-s := Real.coe_toNNReal _ huPos.le
    have huT : u ≤ T := hu.2.trans hFinal.1
    have huTN : Real.toNNReal (u-s) ≤ Real.toNNReal (T-s) :=
      Real.toNNReal_mono (sub_le_sub_right huT _)
    let x := position row-position column
    let y := position j-position column
    have hKernel := abs_sub_truncatedCauchyLebesgueDensity_le_uniform_spacetime
      huNN hDensity huTN hTNN x y
    change |truncatedCauchyLebesgueDensity (Real.toNNReal (T-s)) density cutoff x-
        truncatedCauchyLebesgueDensity (Real.toNNReal (u-s)) density cutoff y| ≤
      C*(((Real.toNNReal (T-s) : ℝ)-(Real.toNNReal (u-s) : ℝ))+|x-y|)/(Real.toNNReal (u-s) : ℝ)^2 at hKernel
    rw [hTCoe, huCoe, show T-s-(u-s) = T-u by ring] at hKernel
    have hxy : |x-y| ≤ radius := by
      dsimp only [x, y]
      rw [show position row-position column-(position j-position column) = position row-position j by ring,
        abs_sub_comm]
      exact hPosition j hj
    have hBound := hKernel.trans (calc
      _ ≤ C*((T-first)+radius)/(u-s)^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub_left hu.1 T) hxy) hC) (sq_nonneg _)
      _ ≤ C*((T-first)+radius)/(first-s)^2 := div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos hFirstElapsed) (pow_le_pow_left₀ hFirstElapsed.le (sub_le_sub_right hu.1 _) 2))
    dsimp only [c, ref, D]
    rw [← mul_sub, abs_mul, abs_of_nonneg hMesh, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hBound hMesh).trans_eq (by ring)
  exact hU.abs_entry_sub_le_of_time_average hSym hRate hs hStart.le hWindow hFinal row column
    nearby c envelope hε hD hM hM' hEnvelope hEnvelopeMass hFarMass hCont hAverage hNearRef hFarValue hRef

end LevyProbe
