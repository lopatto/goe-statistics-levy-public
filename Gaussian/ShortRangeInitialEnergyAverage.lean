module

public import Gaussian.ShortRangeNash
public import Gaussian.ShortRangeKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the initial smoothing energy over the allowed starting times. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the energy identity gives the exact
integrated dissipation of the finite evolution (LSY v4 (3.175)). -/
theorem ShortRangeSolutionOn.integral_dirichletEnergy_eq {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ShortRangeSolutionOn rate f (Icc a b))
    (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i) :
    (∫ t in a..b, shortRangeDirichletEnergy (rate t) (f t)) =
      (∑ i, (f a i)^2) - (∑ i, (f b i)^2) := by
  let energy (t : ℝ) := shortRangeDirichletEnergy (rate t) (f t)
  have hF (i : ι) : ContinuousOn (fun t => f t i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hf.continuousOn
  have hE : ContinuousOn energy (Icc a b) := by
    unfold energy shortRangeDirichletEnergy
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hCont i j).mul (((hF j).sub (hF i)).pow 2)
  have hD (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun u => ∑ i, (f u i)^2)
      (-energy t) (Icc a b) t := hf.hasDerivWithinAt_energy ht (hSym t ht)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hD t ht).continuousWithinAt)
    (fun t ht => (hD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (ContinuousOn.intervalIntegrable_of_Icc hab hE.neg)
  rw [intervalIntegral.integral_neg] at h
  exact neg_injective (h.trans (neg_sub _ _).symm)

/-- `universalityperturbation2`: the starting smoothing error can be
averaged using the starting squared norm and the integrated energy.
This is the deterministic step in LSY v4 (3.174)–(3.175). -/
theorem ShortRangeSolutionOn.average_initialSmoothingError_le {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {a b : ℝ} (hab : a < b) (hf : ShortRangeSolutionOn rate f (Icc a b))
    (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {q : ℝ → ℝ} (hInt : IntervalIntegrable q volume a b)
    {energyWeight normWeight outsideError : ℝ} (hEnergyWeight : 0 ≤ energyWeight) (hNormWeight : 0 ≤ normWeight)
    (hCompare : ∀ t ∈ Icc a b, q t ≤ energyWeight * shortRangeDirichletEnergy (rate t) (f t) +
      normWeight * (∑ i, (f t i)^2) + outsideError) :
    (∫ t in a..b, q t) / (b-a) ≤
      (energyWeight / (b-a) + normWeight) * (∑ i, (f a i)^2) + outsideError := by
  let energy (t : ℝ) := shortRangeDirichletEnergy (rate t) (f t)
  let initial := ∑ i, (f a i)^2
  have hF (i : ι) : ContinuousOn (fun t => f t i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hf.continuousOn
  have hE : ContinuousOn energy (Icc a b) := by
    unfold energy shortRangeDirichletEnergy
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hCont i j).mul (((hF j).sub (hF i)).pow 2)
  have hEnergyInt := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab.le hE
  have hEnergy : (∫ t in a..b, energy t) ≤ initial := by
    rw [hf.integral_dirichletEnergy_eq hab.le hCont hSym]
    exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hAnti := hf.antitoneOn_energy (convex_Icc a b) hSym hRate
  have hPoint (t : ℝ) (ht : t ∈ Icc a b) : q t ≤ energyWeight * energy t + (normWeight * initial + outsideError) := by
    have hNorm := mul_le_mul_of_nonneg_left (hAnti ⟨le_rfl, hab.le⟩ ht ht.1) hNormWeight
    have h := hCompare t ht
    change q t ≤ energyWeight * energy t + normWeight * (∑ i, (f t i)^2) + outsideError at h
    linarith only [h, hNorm]
  let C := normWeight * initial + outsideError
  have hC : IntervalIntegrable (fun _ : ℝ => C) volume a b := continuous_const.intervalIntegrable _ _
  have hBound := intervalIntegral.integral_mono_on (μ := volume) hab.le hInt
    ((hEnergyInt.const_mul energyWeight).add hC) hPoint
  rw [intervalIntegral.integral_add (hEnergyInt.const_mul _) hC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hBound
  have hTotal := hBound.trans (add_le_add (mul_le_mul_of_nonneg_left hEnergy hEnergyWeight) le_rfl)
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  refine hTotal.trans_eq ?_
  dsimp only [C, initial]
  rw [add_mul, add_mul, div_eq_mul_inv]
  have hpos : (b-a) ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hpos]
  ring

variable [DecidableEq ι]

/-- `universalityperturbation2`: a pointwise heat-kernel peak bounds the
squared norm of a rescaled point-source solution because the column
has mass one, as in LSY v4 (3.111). -/
theorem ShortRangeKernelOn.sum_sq_scaled_column_le {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (j : ι) (scale : ℝ) {peak : ℝ}
    (hPeak : ∀ i, U s t i j ≤ peak) : (∑ i, (scale * U s t i j)^2) ≤ scale^2 * peak := by
  calc
    _ ≤ ∑ i, scale^2 * (peak * U s t i j) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow, pow_two (U s t i j)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPeak i)
        (hU.nonneg hSym hRate hs ht i j)) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hU.sum_column hSym hs ht j, mul_one]

end LevyProbe
