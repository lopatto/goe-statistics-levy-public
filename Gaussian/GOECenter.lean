module

public import Gaussian.GOESpectral

/-! Shifting a deterministic Gaussian start and its ordered spectrum. -/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped Matrix

namespace LevyProbe

/-- `universalityperturbation2`: shift the fixed energy `E` to zero. -/
def centeredEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) : UpperEntries n :=
  x - diagonalEntries (fun _ => E)

@[fun_prop]
theorem continuous_centeredEntries {n : ℕ} (E : ℝ) :
    Continuous (centeredEntries (n := n) E) := by
  unfold centeredEntries
  fun_prop

/-- `universalityperturbation2`: centering subtracts the scalar matrix. -/
theorem symmetricFill_centeredEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) :
    symmetricFill (centeredEntries E x) = symmetricFill x - Matrix.scalar (Fin n) E := by
  change symmetricFill x - symmetricFill (diagonalEntries (fun _ => E)) =
    symmetricFill x - Matrix.scalar (Fin n) E
  rw [symmetricFill_diagonalEntries, Matrix.scalar_apply]

/-- `universalityperturbation2`: each indexed eigenvalue shifts by the same scalar. -/
theorem eigenvalue_centeredEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) (i : Fin n) :
    eigenvalue (centeredEntries E x) i = eigenvalue x i - E := by
  classical
  let hA := symmetricFill_isHermitian x
  let hB := symmetricFill_isHermitian (centeredEntries E x)
  let v : Fin (Fintype.card (Fin n)) → ℝ := fun j => hA.eigenvalues₀ j - E
  have hv : Antitone v := fun j k hjk => sub_le_sub_right (hA.eigenvalues₀_antitone hjk) E
  have hpoly : (symmetricFill (centeredEntries E x)).charpoly = ∏ j, (X - C (v j)) := by
    rw [symmetricFill_centeredEntries, Matrix.charpoly_sub_scalar, hA.charpoly_eq, Polynomial.prod_comp]
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, RCLike.ofReal_real_eq_id,
      id_eq]
    have hfactor (j : Fin n) :
        X + C E - C (hA.eigenvalues j) = X - C (hA.eigenvalues j - E) := by
      rw [map_sub]
      ring
    simp_rw [hfactor]
    unfold Matrix.IsHermitian.eigenvalues
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact e.symm.prod_comp (fun j => X - C (v j))
  have hsort : (∏ j, (X - C (v j))).roots.sort (· ≥ ·) = List.ofFn v := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
      (fun j _ => Polynomial.X_sub_C_ne_zero (v j)))]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise] using hv.sortedGE_ofFn
  have hnew := hB.sort_roots_charpoly_eq_eigenvalues₀
  have hre : (RCLike.re : ℝ → ℝ) = id := funext fun _ => rfl
  rw [hre, Multiset.map_id, hpoly] at hnew
  have heigens : hB.eigenvalues₀ = v := List.ofFn_inj.mp (hnew.symm.trans hsort)
  change hB.eigenvalues i = hA.eigenvalues i - E
  unfold Matrix.IsHermitian.eigenvalues
  rw [heigens]

/-- `universalityperturbation2`: centering acts on the deterministic start of a Gaussian law. -/
theorem gaussianFrom_map_centeredEntries {n : ℕ} (E : ℝ) (x : UpperEntries n) (s : ℝ) :
    (gaussianFrom x s).map (centeredEntries E) = gaussianFrom (centeredEntries E x) s := by
  unfold gaussianFrom
  rw [Measure.map_map (continuous_centeredEntries E).measurable (by fun_prop)]
  congr 1
  funext w i
  simp [centeredEntries]
  ring

/-- `correlation`: centering a matrix law shifts each coordinate in its factorial measure. -/
theorem correlation_map_centeredEntries {n k : ℕ} (E : ℝ) (μ : Measure (UpperEntries n)) :
    correlation (μ.map (centeredEntries E)) k =
      (correlation μ k).map (fun a i => a i - E) := by
  classical
  have hc : Measurable (centeredEntries (n := n) E) :=
    (continuous_centeredEntries E).measurable
  have hs : Measurable (fun a : Fin k → ℝ => fun i => a i - E) := by fun_prop
  unfold correlation
  rw [Measure.map_finset_sum hs.aemeasurable]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have he : Measurable (fun x : UpperEntries n => fun j => eigenvalue x (ι j)) :=
    Measurable.of_eval fun j => measurable_eigenvalue (ι j)
  rw [Measure.map_map he hc, Measure.map_map hs he]
  congr 1
  funext x j
  exact eigenvalue_centeredEntries E x (ι j)

end LevyProbe
