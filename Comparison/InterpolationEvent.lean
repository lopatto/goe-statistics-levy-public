module

public import Reduction.Contracts
import Comparison.ResolventHeight
import Mathlib.Topology.Instances.Rat

/-!
# Measurability and height comparison for the interpolation event

At fixed positive spectral heights, a violation of a strict resolvent bound
along the interpolation is already seen at a rational interpolation parameter.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `gvcompare`: the exceptional event for a finite family of spectral parameters. -/
def comparisonBad {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (energy height : Fin m → ℝ) (B : ℝ) : Set (UpperEntries n × UpperEntries n) :=
  {xw | ∃ a : Fin m, ∃ i j γ, γ ∈ Icc (0 : ℝ) 1 ∧
    B < ‖resolventEntry (interpolate p law γ xw) i j (energy a) (height a)‖}

theorem norm_interpolated_resolventEntry_le_of_notMem_comparisonBad
    {α : ℝ} {n m : ℕ} {p : Cutoffs α} {law : EntryLaw α}
    {energy height : Fin m → ℝ} {B : ℝ} {xw : UpperEntries n × UpperEntries n}
    (hx : xw ∉ comparisonBad p law energy height B) (a : Fin m) (i j : Fin n)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    ‖resolventEntry (interpolate p law γ xw) i j (energy a) (height a)‖ ≤ B :=
  le_of_not_gt fun h => hx ⟨a, i, j, γ, hγ, h⟩

/-- `gvcompare`: for each sample the interpolation is continuous in its parameter. -/
theorem continuous_interpolate_parameter {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (xw : UpperEntries n × UpperEntries n) : Continuous (fun γ : ℝ => interpolate p law γ xw) := by
  apply continuous_pi
  intro i
  unfold interpolate
  fun_prop

private theorem exists_rat_unit_of_lt {f : ℝ → ℝ} (hf : Continuous f) {B γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hB : B < f γ) :
    ∃ q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}, B < f (q : ℚ) := by
  by_cases hzero : γ = 0
  · subst γ
    exact ⟨⟨0, by norm_num⟩, by simpa using hB⟩
  by_cases hone : γ = 1
  · subst γ
    exact ⟨⟨1, by norm_num⟩, by simpa using hB⟩
  have hopen : IsOpen {s : ℝ | B < f s} := isOpen_lt continuous_const hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen γ hB
  let a := max 0 (γ - δ)
  let b := min 1 (γ + δ)
  have ha : a < γ := max_lt (lt_of_le_of_ne hγ.1 (Ne.symm hzero)) (by linarith)
  have hb : γ < b := lt_min (lt_of_le_of_ne hγ.2 hone) (by linarith)
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (ha.trans hb)
  have hq : (q : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨(le_max_left (0 : ℝ) (γ - δ)).trans hqa.le, hqb.le.trans (min_le_left (1 : ℝ) (γ + δ))⟩
  refine ⟨⟨q, hq⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor
  · have := (le_max_right (0 : ℝ) (γ - δ)).trans_lt hqa
    linarith
  · have := hqb.trans_le (min_le_right (1 : ℝ) (γ + δ))
    linarith

/-- `gvcompare`: the exceptional event is Borel for positive spectral heights. -/
theorem measurableSet_comparisonBad {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (energy height : Fin m → ℝ) (hheight : ∀ a, 0 < height a) (B : ℝ) :
    MeasurableSet (comparisonBad (n := n) p law energy height B) := by
  let event (a : Fin m) (i j : Fin n) (q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) 1}) :=
    {xw : UpperEntries n × UpperEntries n | B <
      ‖resolventEntry (interpolate p law (q : ℚ) xw) i j (energy a) (height a)‖}
  have heq : comparisonBad (n := n) p law energy height B = ⋃ a, ⋃ i, ⋃ j, ⋃ q, event a i j q := by
    ext xw
    simp only [comparisonBad, mem_ofPred_eq, mem_iUnion, event]
    constructor
    · rintro ⟨a, i, j, γ, hγ, hB⟩
      have hc := ((continuous_resolventEntry i j (energy a) (height a) (hheight a).ne').norm).comp
        (continuous_interpolate_parameter p law xw)
      obtain ⟨q, hq⟩ := exists_rat_unit_of_lt hc hγ hB
      exact ⟨a, i, j, q, hq⟩
    · rintro ⟨a, i, j, q, hq⟩
      exact ⟨a, i, j, (q : ℚ), q.property, hq⟩
  rw [heq]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun q => ?_
  have hG : Measurable (fun xw : UpperEntries n × UpperEntries n =>
      ‖resolventEntry (interpolate p law (q : ℚ) xw) i j (energy a) (height a)‖) :=
    (continuous_resolventEntry i j (energy a) (height a) (hheight a).ne').norm.measurable.comp
      (measurable_interpolate p law n (q : ℚ))
  exact measurableSet_lt measurable_const hG

/-- `gtestimate`: compare the fine bad event with the coarser one. -/
theorem comparisonBad_subset_of_height_ratio {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (energy fine coarse : Fin m → ℝ) (hfine : ∀ a, 0 < fine a) (hcompare : ∀ a, fine a ≤ coarse a)
    {A B : ℝ} (hB : ∀ a, (coarse a / fine a) * A ≤ B) :
    comparisonBad (n := n) p law energy fine B ⊆ comparisonBad p law energy coarse A := by
  rintro xw ⟨a, i, j, γ, hγ, hbad⟩
  by_contra hx
  have hbound (k l : Fin n) := norm_interpolated_resolventEntry_le_of_notMem_comparisonBad hx a k l hγ
  exact (not_le_of_gt hbad) ((norm_resolventEntry_le_height_ratio
    (interpolate p law γ xw) (energy a) (hfine a) (hcompare a) hbound i j).trans (hB a))

/-- `probabilitygijgammaestimate`: a fixed-energy, fixed-height interpolation failure. -/
def pointwiseInterpolationBad {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (E η δ : ℝ) : Set (UpperEntries n × UpperEntries n) :=
  comparisonBad p law (fun _ : Fin 1 => E) (fun _ => η) ((n : ℝ) ^ δ)

theorem measurableSet_pointwiseInterpolationBad {α : ℝ} {n : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) (E η δ : ℝ) (hη : 0 < η) :
    MeasurableSet (pointwiseInterpolationBad (n := n) p law E η δ) :=
  measurableSet_comparisonBad p law _ _ (fun _ => hη) _

end LevyProbe
