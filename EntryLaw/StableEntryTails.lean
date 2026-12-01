module

public import EntryLaw.SymmetricStable
public import EntryLaw.TruncatedMoments
public import EntryLaw.RemovalLaw

/-! The coupled entry coordinates and all-threshold raw and scaled stable tail bounds. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The stable component in the original pair after matrix normalization. -/
def stableEntryValue (α : ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  (n : ℝ)^(-1/α) * x.1

/-- The deforming component of the same normalized pair. -/
def perturbationEntryValue (α : ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  (n : ℝ)^(-1/α) * x.2

/-- The scaled sum in the undeleted matrix. -/
def deformedEntryValue (α : ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  (n : ℝ)^(-1/α) * (x.1 + x.2)

@[fun_prop]
theorem measurable_stableEntryValue (α : ℝ) (n : ℕ) :
    Measurable (stableEntryValue α n) := by unfold stableEntryValue; fun_prop

@[fun_prop]
theorem measurable_perturbationEntryValue (α : ℝ) (n : ℕ) :
    Measurable (perturbationEntryValue α n) := by unfold perturbationEntryValue; fun_prop

@[fun_prop]
theorem measurable_deformedEntryValue (α : ℝ) (n : ℕ) :
    Measurable (deformedEntryValue α n) := by unfold deformedEntryValue; fun_prop

theorem deformedEntryValue_eq_add (α : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    deformedEntryValue α n x = stableEntryValue α n x + perturbationEntryValue α n x := by
  simp [deformedEntryValue, stableEntryValue, perturbationEntryValue, mul_add]

/-- The original removal, applied to the scaled sum on the same pair. -/
def removalEntryValue {α : ℝ} (p : RemovalCutoff α) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  middlePart ((n : ℝ)^(-p.ν)) (deformedEntryValue α n x)

@[fun_prop]
theorem measurable_removalEntryValue {α : ℝ} (p : RemovalCutoff α) (n : ℕ) :
    Measurable (removalEntryValue p n) := by
  unfold removalEntryValue middlePart
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const

/-- This coordinate map gives the marginal of the original removal array. -/
theorem map_removalEntryValue {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α) (n : ℕ) :
    law.joint.map (removalEntryValue p n) =
      (scaledEntryLaw law n).map (middlePart ((n : ℝ)^(-p.ν))) := by
  have hM : Measurable (middlePart ((n : ℝ)^(-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  change law.joint.map (middlePart ((n : ℝ)^(-p.ν)) ∘ deformedEntryValue α n) =
    (law.joint.map (deformedEntryValue α n)).map (middlePart ((n : ℝ)^(-p.ν)))
  exact (Measure.map_map hM (measurable_deformedEntryValue α n)).symm

/-- The closed threshold is valid at all positive levels, including in the coupling. -/
theorem isStableLaw_real_abs_ge_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    {μ : Measure ℝ} (hμ : IsStableLaw α (stableScale α) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → μ.real {x | t ≤ |x|} ≤ C / t^α := by
  let _ : IsProbabilityMeasure μ := hμ.1
  have hlim := tendsto_rpow_mul_isStableLaw_real_abs_gt hα hμ
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2))
  let R := max R₀ 1
  let C := 2 * 2^α + (2*R)^α
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hC : 0 < C := add_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C, hC, ?_⟩
  intro t ht
  have htα : 0 < t^α := Real.rpow_pos_of_pos ht _
  by_cases htR : 2*R ≤ t
  · have hsmall : 0 < t/2 := by positivity
    have hU : R₀ ≤ t/2 := (show R₀ ≤ R from le_max_left R₀ 1).trans (by linarith only [htR])
    have ht₂ := hR₀ (t/2) hU
    have hsub : {x : ℝ | t ≤ |x|} ⊆ {x | t/2 < |x|} :=
      fun x hx => (show t/2 < t by linarith only [ht]).trans_le hx
    have hSpace : μ.real {x | t/2 < |x|} ≤ 2/(t/2)^α := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hsmall _)).mpr
      simpa only [mul_comm] using ht₂.le
    refine ((measureReal_mono hsub).trans hSpace).trans ?_
    rw [Real.div_rpow ht.le (by norm_num)]
    have heq : 2 / (t^α / (2 : ℝ)^α) = (2 * 2^α) / t^α := by
      field_simp [htα.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) α).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)) htα.le
  · have hpow : t^α ≤ (2*R)^α := Real.rpow_le_rpow ht.le (not_le.mp htR).le hα.1.le
    have hC' : (2*R)^α ≤ C := le_add_of_nonneg_left (by positivity)
    exact (measureReal_le_one : μ.real _ ≤ 1).trans ((one_le_div htα).mpr (hpow.trans hC'))

/-- The scaled stable summand from the allowed dependent pair has the matrix-scale tail. -/
theorem stableEntryValue_real_abs_ge_le {α : ℝ} (hα : α ∈ Ioo 0 2) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ t : ℝ, 0 < t →
      law.joint.real {x | t ≤ |stableEntryValue α n x|} ≤ C / ((n : ℝ) * t^α) := by
  obtain ⟨C, hC, htail⟩ := isStableLaw_real_abs_ge_le hα law.stable
  refine ⟨C, hC, fun n hn t ht => ?_⟩
  let s := (n : ℝ)^(-1/α)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < s := Real.rpow_pos_of_pos hn' _
  have hset : {x : ℝ × ℝ | t ≤ |stableEntryValue α n x|} =
      Prod.fst ⁻¹' {x : ℝ | t / s ≤ |x|} := by
    ext x
    change t ≤ |s * x.1| ↔ t/s ≤ |x.1|
    rw [abs_mul, abs_of_pos hs, div_le_iff₀ hs, mul_comm s]
  rw [hset, ← map_measureReal_apply measurable_fst (measurableSet_le measurable_const (by fun_prop))]
  refine (htail (t/s) (div_pos ht hs)).trans_eq ?_
  have hpow : (t/s)^α = (n : ℝ) * t^α := by
    rw [Real.div_rpow ht.le hs.le]
    dsimp only [s]
    rw [← Real.rpow_mul hn'.le, show (-1/α)*α = -1 by field_simp [hα.1.ne'],
      Real.rpow_neg hn'.le, Real.rpow_one, div_inv_eq_mul, mul_comm]
  rw [hpow]

end LevyProbe
