module

public import EntryLaw.ConditionalMoments

/-! The standalone removal cutoff prior to the auxiliary comparison-window choices. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `partialstable`: the raw cutoff `N^b` with its scaled exponent `ν = 1/α - b > 0`. -/
structure RemovalCutoff (α : ℝ) where
  b : ℝ
  ν : ℝ
  b_pos : 0 < b
  ν_eq : ν = 1 / α - b
  ν_pos : 0 < ν

/-- The full standalone parameter range from the definition of a b-removed matrix. -/
def RemovalCutoff.ofRaw {α b : ℝ} (hb : 0 < b) (hba : b < 1 / α) : RemovalCutoff α :=
  ⟨b, 1 / α - b, hb, rfl, sub_pos.mpr hba⟩

/-- The cutoffs induce the same removal as their raw cutoff alone. -/
def Cutoffs.toRemovalCutoff {α : ℝ} (p : Cutoffs α) : RemovalCutoff α :=
  ⟨p.b, p.ν, p.b_pos, p.ν_eq, p.ρ_pos.trans p.ρ_lt_ν⟩

instance {α : ℝ} : Coe (Cutoffs α) (RemovalCutoff α) :=
  ⟨Cutoffs.toRemovalCutoff⟩

@[simp] theorem Cutoffs.toRemovalCutoff_b {α : ℝ} (p : Cutoffs α) :
    (p : RemovalCutoff α).b = p.b := rfl

@[simp] theorem Cutoffs.toRemovalCutoff_ν {α : ℝ} (p : Cutoffs α) :
    (p : RemovalCutoff α).ν = p.ν := rfl

/-- `abremovedmatrix`: retain the entries at or above the scaled standalone threshold. -/
def removedAtCutoff {α : ℝ} (p : RemovalCutoff α) {n : ℕ} (x : UpperEntries n) : UpperEntries n :=
  fun i => middlePart ((n : ℝ) ^ (-p.ν)) (x i)

@[simp] theorem removedAtCutoff_project {α : ℝ} (p : Cutoffs α) {n : ℕ} :
    (removedAtCutoff (p : RemovalCutoff α) : UpperEntries n → UpperEntries n) = removed p := rfl

/-- `abremovedmatrix`: the standalone b-removed upper-array law. -/
def removedLawAtCutoff {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α) (n : ℕ) : Measure (UpperEntries n) :=
  (levySequence law n).map (removedAtCutoff p)

@[simp] theorem removedLawAtCutoff_project {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    removedLawAtCutoff (p : RemovalCutoff α) law n = removedLaw p law n := rfl

@[fun_prop] theorem measurable_removedAtCutoff {α : ℝ} (p : RemovalCutoff α) (n : ℕ) :
    Measurable (removedAtCutoff p : UpperEntries n → UpperEntries n) := by
  refine Measurable.of_eval fun i => ?_
  unfold removedAtCutoff middlePart
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (measurable_pi_apply i) measurable_const

instance removedAtCutoff_probability {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α) (n : ℕ) :
    IsProbabilityMeasure (removedLawAtCutoff p law n) := by
  unfold removedLawAtCutoff
  infer_instance

end LevyProbe
