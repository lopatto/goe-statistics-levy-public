module

public import Gaussian.GOEHalfLineConcentration
public import Gaussian.GOECentralLabelProbability

/-! Fixed-cut GOE concentration on both the oscillator and original matrix carriers. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The half-line count has a two-sided exponential tail at the exact GUE trace center. -/
theorem measureReal_abs_coordinateCount_Iio_sub_trace_ge_le {n : ℕ} (hn : 0 < n) (r D : ℝ) :
    let A := hermiteRestrictionGram n (Iio r)
    (orderedGoeOscillatorLaw n).real {x : Fin n → ℝ | D ≤ |(coordinateCount (Iio r) x : ℝ) - A.trace|} ≤
      2 * Real.exp (3 / 4 + (A * (1 - A)).trace - D / 2) := by
  intro A
  let μ := orderedGoeOscillatorLaw n
  let F (x : Fin n → ℝ) := (coordinateCount (Iio r) x : ℝ) - A.trace
  let C := 3 / 4 + (A * (1 - A)).trace
  have hUp : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * F x)) μ :=
    integrable_coordinateCount_test μ (s := Iio r) measurableSet_Iio measurable_id
      (fun j => Real.exp ((1 / 2 : ℝ) * ((j : ℝ) - A.trace)))
  have hDn : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * -F x)) μ :=
    integrable_coordinateCount_test μ (s := Iio r) measurableSet_Iio measurable_id
      (fun j => Real.exp ((1 / 2 : ℝ) * -((j : ℝ) - A.trace)))
  have hU : (∫ x, Real.exp ((1 / 2 : ℝ) * F x) ∂μ) ≤ Real.exp C := by
    have h := integral_exp_centered_coordinateCount_Iio_orderedGoeOscillatorLaw_le hn r (t := 1 / 2) (by norm_num)
    norm_num at h
    exact h
  have hD : (∫ x, Real.exp ((1 / 2 : ℝ) * -F x) ∂μ) ≤ Real.exp C := by
    have h := integral_exp_centered_coordinateCount_Iio_orderedGoeOscillatorLaw_le hn r (t := -(1 / 2)) (by norm_num)
    norm_num at h
    simpa only [F, mul_neg, neg_mul] using h
  have hUpper := measureReal_expMoment_upper_tail μ F (a := D) (by norm_num) hUp hU
  have hLower := measureReal_expMoment_upper_tail μ (fun x => -F x) (a := D) (by norm_num) hDn hD
  have hSubset : {x | D ≤ |F x|} ⊆ {x | D ≤ F x} ∪ {x | D ≤ -F x} := fun x hx => by
    change D ≤ |F x| at hx
    exact le_abs.mp hx
  calc
    _ ≤ μ.real ({x | D ≤ F x} ∪ {x | D ≤ -F x}) := measureReal_mono hSubset
    _ ≤ μ.real {x | D ≤ F x} + μ.real {x | D ≤ -F x} := measureReal_union_le _ _
    _ ≤ _ := by simpa only [← two_mul, one_div, inv_mul_eq_div] using add_le_add hUpper hLower

private theorem coordinateCount_Iio_scaled_ascendingGOEEigenvalue {n : ℕ} {c : ℝ}
    (hc : 0 < c) (x : UpperEntries n) (r : ℝ) :
    coordinateCount (Iio (c * r)) (c • ascendingGOEEigenvalue x) =
      coordinateCount (Iio r) (sortedEigenvalue x) := by
  have hC : coordinateCount (Iio (c * r)) (c • ascendingGOEEigenvalue x) =
      coordinateCount (Iio r) (ascendingGOEEigenvalue x) := by
    classical
    simp only [coordinateCount_eq_sum, Pi.smul_apply, smul_eq_mul, mem_Iio, mul_lt_mul_iff_of_pos_left hc]
  exact hC.trans (coordinateCount_comp_equiv (Iio r) (sortedEigenvalue x) Fin.revPerm)

/-- A fixed-energy count event on the GOE upper entries is precisely the
corresponding event on the ordered oscillator spectrum. -/
theorem measureReal_coordinateCount_Iio_goe_eq_ordered {n : ℕ} (hn : 0 < n) (r D T : ℝ) :
    (goe n).real {x : UpperEntries n | D ≤ |(coordinateCount (Iio r) (sortedEigenvalue x) : ℝ) - T|} =
      (orderedGoeOscillatorLaw n).real {x : Fin n → ℝ |
        D ≤ |(coordinateCount (Iio (Real.sqrt ((n : ℝ) / 2) * r)) x : ℝ) - T|} := by
  let c := Real.sqrt ((n : ℝ) / 2)
  let S := {x : Fin n → ℝ | D ≤ |(coordinateCount (Iio (c * r)) x : ℝ) - T|}
  let E := ascendingGOEEigenvalue (n := n)
  let scale (x : Fin n → ℝ) := c • x
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hE : Measurable E := Measurable.of_eval fun i => measurable_sortedEigenvalue i.rev
  have hScale : Measurable scale := by unfold scale; fun_prop
  have hCount : Measurable (fun x : Fin n → ℝ => (coordinateCount (Iio (c * r)) x : ℝ)) :=
    (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp (measurable_coordinateCount measurableSet_Iio)
  have hS : MeasurableSet S := (hCount.sub_const T).abs measurableSet_Ici
  change _ = (orderedGoeOscillatorLaw n).real S
  rw [orderedGoeOscillatorLaw, Measure.map_map hScale hE, map_measureReal_apply (hScale.comp hE) hS]
  congr 1
  ext x
  change (D ≤ |(coordinateCount (Iio r) (sortedEigenvalue x) : ℝ) - T|) ↔
    D ≤ |(coordinateCount (Iio (c * r)) (c • ascendingGOEEigenvalue x) : ℝ) - T|
  rw [coordinateCount_Iio_scaled_ascendingGOEEigenvalue hc]

/-- A uniform logarithmic restriction variance gives arbitrary polynomial
concentration at all cuts on which that variance bound is available. -/
theorem eventually_measureReal_abs_coordinateCount_Iio_sub_trace_ge_le {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (A B D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, let G := hermiteRestrictionGram n (Iio r)
      (G * (1 - G)).trace ≤ A + B * Real.log n →
      (orderedGoeOscillatorLaw n).real {x : Fin n → ℝ |
        c * (n : ℝ) ^ δ ≤ |(coordinateCount (Iio r) x : ℝ) - G.trace|} ≤ (n : ℝ) ^ (-D) := by
  have hExp := eventually_exp_add_log_sub_rpow_le hδ (show 0 < c / 2 by positivity)
    (Real.log 2 + 3 / 4 + A) B D
  filter_upwards [hExp, eventually_gt_atTop (0 : ℕ)] with n hB hn
  intro r G hVar
  refine (measureReal_abs_coordinateCount_Iio_sub_trace_ge_le hn r (c * (n : ℝ) ^ δ)).trans ?_
  refine le_trans ?_ hB
  rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_add, Real.exp_le_exp]
  simp only [Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  nlinarith only [hVar]

end LevyProbe
