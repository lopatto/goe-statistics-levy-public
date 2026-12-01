module

public import EntryLaw.RemovalCutoff

/-! The exact scale and product law of the removal coupling. -/

@[expose] public section
noncomputable section

open MeasureTheory

namespace LevyProbe

/-- `partialstable`: a positive scaling moves the inclusive threshold exactly,
consistent with the strict deletion convention. -/
theorem retainedPart_scale {a : ℝ} (ha : 0 < a) (u R : ℝ) :
    middlePart (a * R) (a * u) = a * middlePart R u := by
  simp [middlePart, abs_mul, abs_of_pos ha, mul_le_mul_iff_of_pos_left ha, mul_ite]

/-- `partialstable`: in the original entry units the retention threshold is \(N^b\). -/
theorem scaled_retainedPart_eq_raw_retainedPart {α : ℝ} (p : RemovalCutoff α)
    (n : ℕ) (hn : 0 < n) (u : ℝ) :
    middlePart ((n : ℝ) ^ (-p.ν)) ((n : ℝ) ^ (-1 / α) * u) =
      (n : ℝ) ^ (-1 / α) * middlePart ((n : ℝ) ^ p.b) u := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) ^ (-1 / α) * (n : ℝ) ^ p.b = (n : ℝ) ^ (-p.ν) := by
    rw [← Real.rpow_add hn']
    congr 1
    rw [p.ν_eq]
    ring
  rw [← hpow]
  exact retainedPart_scale (Real.rpow_pos_of_pos hn' _) u _

/-- `abremovedmatrix`: removal preserves the product structure of upper entries. -/
theorem removedLawAtCutoff_eq_pi_map {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α) (n : ℕ) :
    removedLawAtCutoff p law n = Measure.pi (fun _ : UpperIndex n =>
      (scaledEntryLaw law n).map (middlePart ((n : ℝ) ^ (-p.ν)))) := by
  have hm : Measurable (middlePart ((n : ℝ) ^ (-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  change (Measure.pi (fun _ : UpperIndex n => scaledEntryLaw law n)).map
      (fun x i => middlePart ((n : ℝ) ^ (-p.ν)) (x i)) = _
  exact Measure.pi_map_pi (fun _ => hm.aemeasurable)

/-- `abremovedmatrix`: the product-law marginals are the paper's raw-truncated
entries multiplied by \(N^{-1/\alpha}\). -/
theorem removedLawAtCutoff_eq_pi_map_raw {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    (n : ℕ) (hn : 0 < n) :
    removedLawAtCutoff p law n = Measure.pi (fun _ : UpperIndex n =>
      law.joint.map (fun x => (n : ℝ) ^ (-1 / α) * middlePart ((n : ℝ) ^ p.b) (x.1 + x.2))) := by
  rw [removedLawAtCutoff_eq_pi_map]
  congr 1
  funext _
  have hm : Measurable (middlePart ((n : ℝ) ^ (-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  have hscale : Measurable (fun x : ℝ × ℝ => (n : ℝ) ^ (-1 / α) * (x.1 + x.2)) := by fun_prop
  unfold scaledEntryLaw
  simp only [Real.rpow_eq_pow]
  rw [Measure.map_map hm hscale]
  congr 1
  funext x
  exact scaled_retainedPart_eq_raw_retainedPart p n hn (x.1 + x.2)

/-- The removal law is the same product law at its standalone cutoff. -/
theorem removedLaw_eq_pi_map {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    removedLaw p law n = Measure.pi (fun _ : UpperIndex n =>
      (scaledEntryLaw law n).map (middlePart ((n : ℝ) ^ (-p.ν)))) :=
  removedLawAtCutoff_eq_pi_map (p : RemovalCutoff α) law n

/-- The representation of the removal law in original entry units. -/
theorem removedLaw_eq_pi_map_raw {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (n : ℕ) (hn : 0 < n) :
    removedLaw p law n = Measure.pi (fun _ : UpperIndex n =>
      law.joint.map (fun x => (n : ℝ) ^ (-1 / α) * middlePart ((n : ℝ) ^ p.b) (x.1 + x.2))) :=
  removedLawAtCutoff_eq_pi_map_raw (p : RemovalCutoff α) law n hn

end LevyProbe
