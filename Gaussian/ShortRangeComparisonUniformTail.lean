module

public import Gaussian.ShortRangeComparisonEnergyTail
public import Gaussian.ShortRangeComparisonStartGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From fixed lower-time bounds to all lower and upper times. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

/-- A lower endpoint moved by at most `s₀` increases the square root
of its bracket budget by at most four. -/
theorem sqrt_shortRangeBracketBudget_le_of_left_step {s₀ s₁ q u : ℝ}
    (h₀ : 0 < s₀) (h₁ : 0 < s₁) (h₀₁ : s₀ ≤ 2*s₁) (hq : s₁ ≤ q) (hqu : q ≤ u) (hStep : u-q ≤ s₀) :
    Real.sqrt (shortRangeBracketBudget s₀ s₁ q) ≤ 4*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) := by
  have hp : 0 < q+s₁ := by linarith only [hq,h₁]
  have hr : 0 < q-s₁+s₀ := by linarith only [hq,h₀]
  have hp' : 0 < u+s₁ := by linarith only [hp,hqu]
  have hr' : 0 < u-s₁+s₀ := by linarith only [hr,hqu]
  have hP : u+s₁ ≤ 2*(q+s₁) := by linarith only [hStep,h₀₁,hq]
  have hR : u-s₁+s₀ ≤ 2*(q-s₁+s₀) := by linarith only [hStep,hq]
  have hMul : ((u+s₁)^3)*(u-s₁+s₀) ≤ 16*(((q+s₁)^3)*(q-s₁+s₀)) := by
    have hPow := pow_le_pow_left₀ hp'.le hP 3
    refine (mul_le_mul hPow hR hr'.le (by positivity)).trans_eq ?_
    ring
  have hBudget : shortRangeBracketBudget s₀ s₁ q ≤ 16*shortRangeBracketBudget s₀ s₁ u := by
    have hDen (x : ℝ) : shortRangeBracketBudget s₀ s₁ x = 1/((x+s₁)^3*(x-s₁+s₀)) := by
      simp only [shortRangeBracketBudget,one_div,mul_inv]
    rw [hDen q,hDen u,mul_one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (q+s₁)^3*(q-s₁+s₀))
      (by positivity : 0 < (u+s₁)^3*(u-s₁+s₀))).2
    simpa only [one_mul] using hMul
  have h := Real.sqrt_le_sqrt hBudget
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),show (16:ℝ) = 4^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)] at h
  exact h

/-- Energy-minus-drift increments telescope between nested times. -/
theorem shortRangeComparisonEnergyRemainder_add {Ω ι : Type*} [Fintype ι]
    (scale : ℝ) (diff : ℝ → Ω → ι → ℝ) (drift : ℝ → Ω → ℝ) (ω : Ω) {q u v : ℝ}
    (hqu : IntervalIntegrable (fun t => drift t ω) volume q u)
    (huv : IntervalIntegrable (fun t => drift t ω) volume u v) :
    shortRangeComparisonEnergyRemainder scale q diff drift ω v =
      shortRangeComparisonEnergyRemainder scale q diff drift ω u+
      shortRangeComparisonEnergyRemainder scale u diff drift ω v := by
  unfold shortRangeComparisonEnergyRemainder
  rw [← intervalIntegral.integral_add_adjacent_intervals hqu huv]
  ring

/-- `universalityperturbation2`: union bounding only the deterministic
lower-time sections controls every pair of actual comparison times.
The upper-time supremum is already included in each section bound. -/
theorem measure_good_shortRangeComparisonEnergyRemainder_uniform_le_of_grid
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (scale : ℝ) (diff : ℝ → Ω → ι → ℝ) (drift : ℝ → Ω → ℝ)
    {s₀ s₁ b η : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (h₀₁ : s₀ ≤ 2*s₁) (hη : 0 ≤ η)
    (good : Set Ω) (hDrift : ∀ ω ∈ good, ContinuousOn (fun t => drift t ω) (Icc s₁ b))
    (grid : Finset ℝ) (hGrid : ↑grid ⊆ Icc s₁ b)
    (hCover : ∀ u ∈ Icc s₁ b, ∃ q ∈ grid, q ≤ u ∧ u-q ≤ s₀)
    {fail : ℝ≥0∞} (hSections : ∀ q ∈ grid,
      P (good ∩ {ω | ∃ v ∈ Icc q b, η*Real.sqrt (shortRangeBracketBudget s₀ s₁ q) <
        |shortRangeComparisonEnergyRemainder scale q diff drift ω v|}) ≤ fail) :
    P (good ∩ {ω | ∃ u ∈ Icc s₁ b, ∃ v ∈ Icc u b,
      (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
        |shortRangeComparisonEnergyRemainder scale u diff drift ω v|}) ≤ (grid.card:ℝ≥0∞)*fail := by
  let R (q v : ℝ) (ω : Ω) := shortRangeComparisonEnergyRemainder scale q diff drift ω v
  let bad (q : ℝ) := good ∩ {ω | ∃ v ∈ Icc q b, η*Real.sqrt (shortRangeBracketBudget s₀ s₁ q) < |R q v ω|}
  have hSub : good ∩ {ω | ∃ u ∈ Icc s₁ b, ∃ v ∈ Icc u b,
      (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) < |R u v ω|} ⊆ ⋃ q ∈ grid, bad q := by
    rintro ω ⟨hω,u,hu,v,hv,hLarge⟩
    obtain ⟨q,hq,hqu,hStep⟩ := hCover u hu
    by_contra hNo
    have hSmall (t : ℝ) (ht : t ∈ Icc q b) : |R q t ω| ≤ η*Real.sqrt (shortRangeBracketBudget s₀ s₁ q) := by
      apply le_of_not_gt
      intro h
      exact hNo (mem_iUnion₂.mpr ⟨q,hq,hω,t,ht,h⟩)
    have hQ := hGrid hq
    have hqU : IntervalIntegrable (fun t => drift t ω) volume q u :=
      ((hDrift ω hω).mono (Icc_subset_Icc hQ.1 hu.2)).intervalIntegrable_of_Icc hqu
    have huV : IntervalIntegrable (fun t => drift t ω) volume u v :=
      ((hDrift ω hω).mono (Icc_subset_Icc hu.1 hv.2)).intervalIntegrable_of_Icc hv.1
    have hEq : R u v ω = R q v ω-R q u ω := by
      have h := shortRangeComparisonEnergyRemainder_add scale diff drift ω hqU huV
      change R q v ω = R q u ω+R u v ω at h
      linarith only [h]
    have hBudget := mul_le_mul_of_nonneg_left (sqrt_shortRangeBracketBudget_le_of_left_step h₀ h₁ h₀₁
      hQ.1 hqu hStep) hη
    have hBound := (abs_sub (R q v ω) (R q u ω)).trans
      (add_le_add (hSmall v ⟨hqu.trans hv.1,hv.2⟩) (hSmall u ⟨hqu,hu.2⟩))
    change (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) < |R u v ω| at hLarge
    rw [hEq] at hLarge
    nlinarith only [hLarge,hBound,hBudget]
  calc
    _ ≤ P (⋃ q ∈ grid, bad q) := measure_mono hSub
    _ ≤ ∑ q ∈ grid, P (bad q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ grid, fail := Finset.sum_le_sum hSections
    _ = _ := by simp [nsmul_eq_mul]

end LevyProbe
