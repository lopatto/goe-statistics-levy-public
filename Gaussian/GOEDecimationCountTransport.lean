module

public import Gaussian.GOEOrderedDensity
public import Gaussian.GOEDecimationVandermonde
public import Gaussian.GOESortedChambers
public import Gaussian.GOECount

/-! Interval counts under coordinate reindexing, sorting and the oscillator scaling. -/

@[expose] public section

noncomputable section

open Equiv MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Finite coordinate counts are measurable for any measurable counting set. -/
theorem measurable_coordinateCount {n : ℕ} {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (coordinateCount (n := n) s) := by
  classical
  change Measurable (fun x : Fin n → ℝ => coordinateCount s x)
  simp_rw [coordinateCount_eq_sum]
  apply Finset.measurable_sum _
  intro i _
  exact Measurable.ite ((measurable_pi_apply i) hs) measurable_const measurable_const

/-- The number counted is at most the length of the tuple. -/
theorem coordinateCount_le {n : ℕ} (s : Set ℝ) (x : Fin n → ℝ) : coordinateCount s x ≤ n := by
  classical
  unfold coordinateCount
  simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i ∈ s))

/-- Coordinate counts are unchanged by a bijective reindexing. -/
theorem coordinateCount_comp_equiv {m n : ℕ} (s : Set ℝ) (x : Fin n → ℝ) (e : Fin m ≃ Fin n) :
    coordinateCount s (x ∘ e) = coordinateCount s x := by
  classical
  simp only [coordinateCount_eq_sum, Function.comp_apply]
  exact e.sum_comp (fun i => if x i ∈ s then (1 : ℕ) else 0)

/-- The count of a concatenation is the sum of the two block counts. -/
theorem coordinateCount_append {m n : ℕ} (s : Set ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    coordinateCount s (Fin.append x y) = coordinateCount s x + coordinateCount s y := by
  classical
  simp only [coordinateCount_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Sorting a tuple with distinct values preserves its count and yields an increasing tuple. -/
theorem sortDistinctTuple_count_and_strictMono {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (s : Set ℝ) :
    coordinateCount s (sortDistinctTuple x) = coordinateCount s x ∧ StrictMono (sortDistinctTuple x) := by
  let σ := Tuple.sort x
  have h : StrictMono (x ∘ σ) := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  rw [sortDistinctTuple_eq_of_mem (show x ∈ permutationChamber σ from h)]
  exact ⟨coordinateCount_comp_equiv s x σ, h⟩

/-- The deterministic count comparison in the sum-indexed rank coordinates. -/
theorem coordinateCount_le_twice_evenRankSubtuple_add_one {n : ℕ} {x : Fin (n+(n+1)) → ℝ}
    (hx : Monotone x) (a b : ℝ) : coordinateCount (Icc a b) x ≤
      2 * coordinateCount (Icc a b) (evenRankSubtuple x) + 1 := by
  let e := finCongr (by omega : 2 * n + 1 = n+(n+1))
  have he : Monotone e := by
    intro i j hij
    exact hij
  have h := coordinateCount_le_twice_evenRank_add_one (x ∘ e) (hx.comp he) a b
  rw [coordinateCount_comp_equiv _ _ e] at h
  exact h

/-- The unfolded window in the manuscript has oscillator radius `π R / √(2 n)`. -/
theorem coordinateCount_scaled_ascendingGOEEigenvalue {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (R : ℝ) :
    coordinateCount (Icc (-(goeHermiteMicroscopicScale n * R)) (goeHermiteMicroscopicScale n * R))
      (Real.sqrt ((n : ℝ)/2) • ascendingGOEEigenvalue x) = unfoldedEigenvalueCount x R := by
  let d := goeHermiteMicroscopicScale n
  let c := Real.sqrt ((n : ℝ)/2)
  let D := (n : ℝ) * semicircleDensity 0
  let s := Icc (-(d*R)) (d*R)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr hn) semicircleDensity_zero_pos
  have hcd : d * D = c := goeHermiteMicroscopicScale_mul_unfolding hn
  have hrev : c • ascendingGOEEigenvalue x = (c • sortedEigenvalue x) ∘ Fin.revPerm := rfl
  change coordinateCount s (c • ascendingGOEEigenvalue x) = _
  rw [hrev, coordinateCount_comp_equiv s (c • sortedEigenvalue x) Fin.revPerm]
  have hu : c * (R / D) = d * R := by
    rw [← hcd]
    calc
      _ = d * ((R / D) * D) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hD.ne']
  have hl : c * (-R / D) = -(d * R) := by rw [neg_div, mul_neg, hu]
  unfold coordinateCount unfoldedEigenvalueCount spectralCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change c * sortedEigenvalue x i ∈ Icc (-(d*R)) (d*R) ↔
    sortedEigenvalue x i ∈ Icc (-R / D) (R / D)
  rw [← hl, ← hu]
  simp only [mem_Icc, mul_le_mul_iff_of_pos_left hc]

/-- The raw oscillator-law count moments are the manuscript's unfolded count moments. -/
theorem integral_coordinateCount_pow_orderedGoeOscillatorLaw {n : ℕ} (hn : 0 < n) (R : ℝ) (k : ℕ) :
    (∫ x : Fin n → ℝ, (coordinateCount (Icc (-(goeHermiteMicroscopicScale n * R))
      (goeHermiteMicroscopicScale n * R)) x : ℝ) ^ k ∂(orderedGoeOscillatorLaw n)) =
      ∫ x, (unfoldedEigenvalueCount x R : ℝ)^k ∂goe n := by
  let s := Icc (-(goeHermiteMicroscopicScale n * R)) (goeHermiteMicroscopicScale n * R)
  let f (x : Fin n → ℝ) := (coordinateCount s x : ℝ)^k
  have hf : Measurable f := ((Measurable.of_discrete (f := fun q : ℕ => (q : ℝ))).comp
     (measurable_coordinateCount measurableSet_Icc)).pow_const k
  have hAsc : Measurable (ascendingGOEEigenvalue (n := n)) := Measurable.of_eval fun i => measurable_sortedEigenvalue i.rev
  have hScale : Measurable (fun x : Fin n → ℝ => Real.sqrt ((n : ℝ)/2) • x) := by fun_prop
  change (∫ x, f x ∂(orderedGoeOscillatorLaw n)) = _
  rw [orderedGoeOscillatorLaw, integral_map hScale.aemeasurable hf.aestronglyMeasurable]
  have hs : Measurable (fun x : Fin n → ℝ => f (Real.sqrt ((n : ℝ)/2) • x)) := hf.comp hScale
  rw [integral_map hAsc.aemeasurable hs.aestronglyMeasurable]
  unfold f s
  simp_rw [coordinateCount_scaled_ascendingGOEEigenvalue hn]

end LevyProbe
