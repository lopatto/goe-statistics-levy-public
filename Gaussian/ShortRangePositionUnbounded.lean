module

public import Gaussian.ShortRangePositionExhaustion

/-! The stopped position tail on a capped reciprocal path with no position restriction. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Interval NNReal

namespace LevyProbe

/-- The total position energy controls every capped path, with constants
independent of both the gap cap and the auxiliary bound on positions. -/
theorem measure_shortRange_positions_prefixCrossing_le_unbounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (T : ℝ≥0) (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x r force : ℝ → ι → Ω → ℝ)
    (hxA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (x s i))
    (hrA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (r s i))
    (hxC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => x s i w))
    (hrC : ∀ w i, Continuous (fun s => r s i w))
    {σ D M N R : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (hR : 0 < R)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (0:ℝ) T → |r s i w| ≤ D)
    (hX : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      x b i w-x a i w = σ*(B i b w-B i a w) + ∫ s in (a:ℝ)..b, r s i w)
    (c : ι → ι → ℝ) (hSym : ∀ i j, c j i = c i j) (hMask : ∀ i j, c i j ≤ 1)
    (hSafe : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, w ∈ G s →
      (∀ i j, c i j ≠ 0 → x s i w ≠ x s j w) ∧
      (∀ i, |force s i w| ≤ M) ∧
      (∀ i, r s i w = N⁻¹*(∑ j, c i j/(x s i w-x s j w))+force s i w))
    (hInitial : Integrable (fun w => ∑ i, (1+(x 0 i w)^2)) P) :
    let K := 1+M^2+σ^2+(Fintype.card ι:ℝ)/N
    P {w | ∃ u ∈ Icc (0:ℝ) T, (∃ i, R < |x u i w|) ∧ ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} ≤
      ENNReal.ofReal (Real.exp (K*(T:ℝ))*(∫ w, ∑ i, (1+(x 0 i w)^2) ∂P)/(1+R^2)) := by
  intro K
  apply measure_shortRange_positions_prefixCrossing_le_of_positionCaps x G hxC
  intro k
  let L := (k:ℝ)+1
  let H (s : ℝ) : Set Ω := G s ∩ {w | ∀ i, |x s i w| ≤ L}
  have hL : 0 < L := by unfold L; positivity
  have hHM (s : ℝ≥0) : MeasurableSet[ℱ s] (H s) := by
    let _ : MeasurableSpace Ω := ℱ s
    have hMeas (i : ι) : MeasurableSet[ℱ s] {w | |x s i w| ≤ L} :=
      measurableSet_le (hxA s i).abs measurable_const
    have hSet : {w | ∀ i, |x s i w| ≤ L} = ⋂ i, {w | |x s i w| ≤ L} := by ext w; simp
    unfold H
    rw [hSet]
    exact (hG s).inter (MeasurableSet.iInter hMeas)
  have hHO : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ H s} := by
    filter_upwards [hOpen,hxC] with w hw hC
    have hEq : {s : ℝ | w ∉ H s} = {s : ℝ | w ∉ G s} ∪ ⋃ i, {s : ℝ | L < |x s i w|} := by
      classical
      ext s
      by_cases h : w ∈ G s <;> simp [H,h,not_le]
    rw [hEq]
    exact hw.union (isOpen_iUnion fun i => isOpen_lt continuous_const (hC i).abs)
  have hHS : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, w ∈ H s →
      (∀ i, |x s i w| ≤ L) ∧
      (∀ i j, c i j ≠ 0 → x s i w ≠ x s j w) ∧
      (∀ i, |force s i w| ≤ M) ∧
      (∀ i, r s i w = N⁻¹*(∑ j, c i j/(x s i w-x s j w))+force s i w) :=
    hSafe.mono fun w hw s hs hH => ⟨hH.2,hw s hs hH.1⟩
  exact measure_shortRange_positions_prefixCrossing_le hB T H hHM hHO x r force
    hxA hrA hxC hrC hN hM hR hL hrB hX c hSym hMask hHS hInitial

end LevyProbe
