module

public import Gaussian.ShortRangeComparisonSDEUniformTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformity in all source labels preserves overwhelming probability. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace LevyProbe

/-- No independence is needed between the comparison remainders at
various source labels because the joint event is a finite union. -/
theorem measure_good_shortRangeComparisonEnergyRemainder_all_sources_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {n : ℕ} (P : Measure Ω)
    (p : Fin n → ShortRangeComparisonPaths Ω ι) (sources : Finset (Fin n)) (good : Set Ω)
    (scale σ s₀ s₁ last η : ℝ) {failure : ℝ≥0∞}
    (hSources : ∀ source ∈ sources, P (good ∩ {ω | ∃ u ∈ Icc s₁ last, ∃ v ∈ Icc u last,
      (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
        |shortRangeComparisonEnergyRemainder scale u (p source).diff ((p source).drift scale σ) ω v|}) ≤ failure) :
    P (good ∩ {ω | ∃ source ∈ sources, ∃ u ∈ Icc s₁ last, ∃ v ∈ Icc u last,
      (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
        |shortRangeComparisonEnergyRemainder scale u (p source).diff ((p source).drift scale σ) ω v|}) ≤
        (n:ℝ≥0∞)*failure := by
  let bad (j : Fin n) := good ∩ {ω | ∃ u ∈ Icc s₁ last, ∃ v ∈ Icc u last,
    (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
      |shortRangeComparisonEnergyRemainder scale u (p j).diff ((p j).drift scale σ) ω v|}
  have hCover : good ∩ {ω | ∃ source ∈ sources, ∃ u ∈ Icc s₁ last, ∃ v ∈ Icc u last,
      (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
        |shortRangeComparisonEnergyRemainder scale u (p source).diff ((p source).drift scale σ) ω v|} ⊆
      ⋃ j ∈ sources, bad j := by
    rintro ω ⟨hω,j,hj,hbad⟩
    exact mem_iUnion₂.mpr ⟨j,hj,hω,hbad⟩
  calc
    _ ≤ P (⋃ j ∈ sources, bad j) := measure_mono hCover
    _ ≤ ∑ j ∈ sources, P (bad j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ sources, failure := Finset.sum_le_sum hSources
    _ = (sources.card:ℝ≥0∞)*failure := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by
      have hCard : sources.card ≤ n := by simpa only [Fintype.card_fin] using sources.card_le_univ
      exact_mod_cast hCard) _

/-- The threshold used in the all-label comparison is a fixed multiple
of `n^ε` times the actual square-root bracket envelope. -/
theorem shortRangeComparisonEnergy_scaled_gaussian_exponent {n : ℕ} (hn : 0 < n)
    {scale C : ℝ} (hScale : 0 < scale) (hC : 0 < C) (ε : ℝ) :
    let η := 8*scale*C^2*(n:ℝ)^ε;
    -(η^2)/(128*scale^2*C^4) = -(n:ℝ)^(2*ε)/2 := by
  intro η
  have hn₀ : 0 ≤ (n:ℝ) := by exact_mod_cast hn.le
  have hPow : ((n:ℝ)^ε)^2 = (n:ℝ)^(2*ε) := by
    rw [← Real.rpow_mul_natCast hn₀ ε 2]
    congr 1
    norm_num
    ring
  unfold η
  simp only [mul_pow,hPow]
  field_simp [hScale.ne',hC.ne']
  ring

/-- The union of at most `n(n+1)` source and lower-date tests still has
any prescribed inverse-power probability at the comparison threshold. -/
theorem eventually_shortRangeComparisonEnergy_gaussian_source_union_le_nat_rpow {ε : ℝ} (hε : 0 < ε)
    (D : ℝ) : ∀ᶠ n : ℕ in atTop,
      (n:ℝ≥0∞)*(((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(n:ℝ)^(2*ε)/2)))) ≤
        ENNReal.ofReal ((n:ℝ)^(-D)) := by
  filter_upwards [eventually_shortRangeComparisonEnergy_gaussian_union_le_nat_rpow hε (D+1),
    eventually_ge_atTop (1:ℕ)] with n hErr hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  calc
    _ ≤ (n:ℝ≥0∞)*ENNReal.ofReal ((n:ℝ)^(-(D+1))) := mul_le_mul_right hErr _
    _ = ENNReal.ofReal ((n:ℝ)*(n:ℝ)^(-(D+1))) := by
      rw [ENNReal.ofReal_mul hn₀.le,ENNReal.ofReal_natCast]
    _ = _ := by
      congr 1
      calc
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(D+1)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring

end LevyProbe
