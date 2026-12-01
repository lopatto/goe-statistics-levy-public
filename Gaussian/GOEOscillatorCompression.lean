module

public import Gaussian.GOEDecimationHalfLine
public import Gaussian.GOEMinor

/-! Principal interlacing in the common oscillator scale for adjacent GOEs. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The oscillator-scaled GOE independent entries. -/
def goeOscillatorEntryLaw (n : ℕ) : Measure (UpperEntries n) :=
  (goe n).map (fun x => Real.sqrt ((n : ℝ) / 2) • x)

instance goeOscillatorEntryLaw_probability (n : ℕ) : IsProbabilityMeasure (goeOscillatorEntryLaw n) :=
  (Measure.isProbabilityMeasure_map_iff (show Measurable (fun x : UpperEntries n =>
    Real.sqrt ((n : ℝ) / 2) • x) by fun_prop).aemeasurable).mpr inferInstance

private theorem measurable_ascendingGOEEigenvalue (n : ℕ) : Measurable (ascendingGOEEigenvalue (n := n)) :=
  Measurable.of_eval fun i => measurable_sortedEigenvalue i.rev

/-- Sorting the oscillator-scaled entries gives the normalized ordered oscillator spectrum. -/
theorem map_ascendingGOEEigenvalue_goeOscillatorEntryLaw (n : ℕ) :
    (goeOscillatorEntryLaw n).map ascendingGOEEigenvalue = orderedGoeOscillatorLaw n := by
  let c := Real.sqrt ((n : ℝ) / 2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hE : Measurable (ascendingGOEEigenvalue (n := n)) := measurable_ascendingGOEEigenvalue n
  have hS : Measurable (fun x : UpperEntries n => c • x) := by fun_prop
  have hT : Measurable (fun x : Fin n → ℝ => c • x) := by fun_prop
  unfold goeOscillatorEntryLaw orderedGoeOscillatorLaw
  rw [Measure.map_map hE hS, Measure.map_map hT hE]
  congr 1
  funext x i
  exact sortedEigenvalue_smul hc x i.rev

/-- Principal compression preserves the common oscillator scale exactly. -/
theorem map_principal_goeOscillatorEntryLaw {n : ℕ} (hn : 0 < n) (f : Fin n ↪o Fin (n + 1)) :
    (goeOscillatorEntryLaw (n + 1)).map (principalUpperEntries f) = goeOscillatorEntryLaw n := by
  let a := Real.sqrt (((n + 1 : ℕ) : ℝ) / 2)
  let b := Real.sqrt ((n : ℝ) / 2)
  let c := Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ))
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hScale : b * c = a := by
    unfold a b c
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hN.ne']
  have hP : Measurable (principalUpperEntries f) := (continuous_principalUpperEntries f).measurable
  have hB : Measurable (fun x : UpperEntries n => b • x) := by fun_prop
  have hA : Measurable (fun x : UpperEntries (n + 1) => a • x) := by fun_prop
  have hC : Measurable (fun x : UpperEntries (n + 1) => c • principalUpperEntries f x) := hP.const_smul c
  unfold goeOscillatorEntryLaw
  rw [Measure.map_map hP hA, ← goe_map_rescaledPrincipal hn f, Measure.map_map hB hC]
  congr 1
  funext x i
  change a * principalUpperEntries f x i = b * (c * principalUpperEntries f x i)
  rw [← mul_assoc, hScale]

/-- In adjacent sizes an interlacing principal block loses at most one entry
of a strict half-line count. -/
theorem coordinateCount_Iio_principal_bounds {n : ℕ} (f : Fin n ↪o Fin (n + 1))
    (x : UpperEntries (n + 1)) (r : ℝ) :
    coordinateCount (Iio r) (sortedEigenvalue (principalUpperEntries f x)) ≤
      coordinateCount (Iio r) (sortedEigenvalue x) ∧
    coordinateCount (Iio r) (sortedEigenvalue x) ≤
      coordinateCount (Iio r) (sortedEigenvalue (principalUpperEntries f x)) + 1 := by
  classical
  let a (i : Fin n) : ℕ := if sortedEigenvalue (principalUpperEntries f x) i < r then 1 else 0
  let b (i : Fin (n + 1)) : ℕ := if sortedEigenvalue x i < r then 1 else 0
  have h₁ (i : Fin n) : a i ≤ b i.succ := by
    by_cases h : sortedEigenvalue (principalUpperEntries f x) i < r
    · simp [a, b, h, (sortedEigenvalue_principal_interlaces f x i).1.trans_lt h]
    · simp [a, h]
  have h₂ (i : Fin n) : b i.castSucc ≤ a i := by
    by_cases h : sortedEigenvalue x i.castSucc < r
    · simp [a, b, h, (sortedEigenvalue_principal_interlaces f x i).2.trans_lt h]
    · simp [b, h]
  have hLast : b (Fin.last n) ≤ 1 := by unfold b; split_ifs <;> omega
  simp only [coordinateCount_eq_sum, mem_Iio]
  change (∑ i : Fin n, a i) ≤ (∑ i : Fin (n + 1), b i) ∧
    (∑ i : Fin (n + 1), b i) ≤ (∑ i : Fin n, a i) + 1
  constructor
  · rw [Fin.sum_univ_succ]
    exact (Finset.sum_le_sum fun i _ => h₁ i).trans (Nat.le_add_left _ _)
  · rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun i _ => h₂ i) hLast

/-- Strict half-line count means in the ordered GOE oscillator coordinates. -/
def goeOscillatorCountMean (n : ℕ) (r : ℝ) : ℝ :=
  ∫ x : Fin n → ℝ, (coordinateCount (Iio r) x : ℝ) ∂orderedGoeOscillatorLaw n

private theorem goeOscillatorCountMean_eq_integral_sorted (n : ℕ) (r : ℝ) :
    goeOscillatorCountMean n r =
      ∫ x : UpperEntries n, (coordinateCount (Iio r) (sortedEigenvalue x) : ℝ) ∂goeOscillatorEntryLaw n := by
  have hm : Measurable (fun x : Fin n → ℝ => (coordinateCount (Iio r) x : ℝ)) :=
    (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp (measurable_coordinateCount measurableSet_Iio)
  rw [goeOscillatorCountMean, ← map_ascendingGOEEigenvalue_goeOscillatorEntryLaw n,
    integral_map (measurable_ascendingGOEEigenvalue n).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun j : ℕ => (j : ℝ)) (coordinateCount_comp_equiv (Iio r) (sortedEigenvalue x) Fin.revPerm)

/-- The mean GOE half-line count increases by at most one in adjacent oscillator sizes. -/
theorem goeOscillatorCountMean_succ_bounds {n : ℕ} (hn : 0 < n) (r : ℝ) :
    goeOscillatorCountMean n r ≤ goeOscillatorCountMean (n + 1) r ∧
      goeOscillatorCountMean (n + 1) r ≤ goeOscillatorCountMean n r + 1 := by
  let f : Fin n ↪o Fin (n + 1) := Fin.castSuccOrderEmb
  let μ := goeOscillatorEntryLaw (n + 1)
  let a (x : UpperEntries (n + 1)) := (coordinateCount (Iio r) (sortedEigenvalue (principalUpperEntries f x)) : ℝ)
  let b (x : UpperEntries (n + 1)) := (coordinateCount (Iio r) (sortedEigenvalue x) : ℝ)
  have hA (m : ℕ) : Measurable (sortedEigenvalue (n := m)) := Measurable.of_eval fun i => measurable_sortedEigenvalue i
  have hP : Measurable (principalUpperEntries f) := (continuous_principalUpperEntries f).measurable
  have hCount : Measurable (fun x : Fin n → ℝ => (coordinateCount (Iio r) x : ℝ)) :=
    (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp (measurable_coordinateCount measurableSet_Iio)
  have hSmall : goeOscillatorCountMean n r = ∫ x, a x ∂μ := by
    rw [goeOscillatorCountMean_eq_integral_sorted, ← map_principal_goeOscillatorEntryLaw hn f]
    exact integral_map hP.aemeasurable (hCount.comp (hA n)).aestronglyMeasurable
  have hLarge : goeOscillatorCountMean (n + 1) r = ∫ x, b x ∂μ := goeOscillatorCountMean_eq_integral_sorted _ _
  have ha : Integrable a μ := integrable_coordinateCount_test μ measurableSet_Iio ((hA n).comp hP) Nat.cast
  have hb : Integrable b μ := integrable_coordinateCount_test μ measurableSet_Iio (hA (n + 1)) Nat.cast
  have hba : ∀ x, a x ≤ b x ∧ b x ≤ a x + 1 := fun x => by
    obtain ⟨h₁, h₂⟩ := coordinateCount_Iio_principal_bounds f x r
    constructor
    · dsimp [a, b]
      exact_mod_cast h₁
    · dsimp [a, b]
      exact_mod_cast h₂
  rw [hSmall, hLarge]
  refine ⟨integral_mono ha hb (fun x => (hba x).1), ?_⟩
  have h := integral_mono hb (ha.add (integrable_const 1)) (fun x => (hba x).2)
  change _ ≤ ∫ x, a x + 1 ∂μ at h
  rw [integral_add ha (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact h

end LevyProbe
