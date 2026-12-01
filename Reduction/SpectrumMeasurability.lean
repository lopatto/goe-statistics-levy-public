module

public import CanonicalDefinitions
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

open MeasureTheory Polynomial

namespace LevyProbe

private abbrev OrderedSpectrum (n : ℕ) := {a : Fin n → ℝ // Antitone a}

/-- Encode the ordered spectrum by evaluations of its monic polynomial at the naturals. -/
private def spectrumEvaluations {n : ℕ} (a : OrderedSpectrum n) (k : ℕ) : ℝ :=
  ∏ i : Fin n, ((k : ℝ) - a.1 i)

private theorem spectrumEvaluations_injective {n : ℕ} :
    Function.Injective (spectrumEvaluations (n := n)) := by
  classical
  intro a b heval
  have hpoly :
      (∏ i : Fin n, (X - C (a.1 i))) = ∏ i : Fin n, (X - C (b.1 i)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨k, rfl⟩
    simpa [spectrumEvaluations, Polynomial.eval_prod] using congrFun heval k
  have sortedRoots (c : OrderedSpectrum n) :
      (∏ i : Fin n, (X - C (c.1 i))).roots.sort (· ≥ ·) = List.ofFn c.1 := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
      (fun i _ => Polynomial.X_sub_C_ne_zero (c.1 i)))]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Fin.univ_val_map,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simpa only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise] using c.2.sortedGE_ofFn
  exact Subtype.ext (List.ofFn_inj.mp ((sortedRoots a).symm.trans (hpoly ▸ sortedRoots b)))

private theorem measurableEmbedding_spectrumEvaluations (n : ℕ) :
    MeasurableEmbedding (spectrumEvaluations (n := n)) := by
  let : PolishSpace (OrderedSpectrum n) := isClosed_antitone.polishSpace
  have hcontinuous : Continuous (spectrumEvaluations (n := n)) := by
    apply continuous_pi
    intro k
    exact continuous_finsetProd _ (fun i _ =>
      continuous_const.sub ((continuous_apply i).comp continuous_subtype_val))
  exact hcontinuous.measurableEmbedding spectrumEvaluations_injective

private theorem measurable_orderedSpectrum (n : ℕ) :
    Measurable (fun x : UpperEntries n =>
      (⟨(symmetricFill_isHermitian x).eigenvalues₀,
        (symmetricFill_isHermitian x).eigenvalues₀_antitone⟩ :
        OrderedSpectrum (Fintype.card (Fin n)))) := by
  apply (measurableEmbedding_spectrumEvaluations _).measurable_comp_iff.mp
  apply Measurable.of_eval
  intro k
  have heval (x : UpperEntries n) :
      (∏ i : Fin (Fintype.card (Fin n)), ((k : ℝ) -
        (symmetricFill_isHermitian x).eigenvalues₀ i)) =
      (Matrix.scalar (Fin n) (k : ℝ) - symmetricFill x).det := by
    rw [← Matrix.eval_charpoly, (symmetricFill_isHermitian x).charpoly_eq]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, RCLike.ofReal_real_eq_id, id_eq]
    unfold Matrix.IsHermitian.eigenvalues
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact (e.symm.prod_comp (fun i => (k : ℝ) - (symmetricFill_isHermitian x).eigenvalues₀ i)).symm
  change Measurable (fun x => ∏ i : Fin (Fintype.card (Fin n)),
    ((k : ℝ) - (symmetricFill_isHermitian x).eigenvalues₀ i))
  simp_rw [heval]
  have hfill : Continuous (symmetricFill (n := n)) := by
    exact continuous_pi fun i => continuous_pi fun j => continuous_apply _
  exact (continuous_const.sub hfill).matrix_det.measurable

/-- `correlation`: each ordered eigenvalue of the real symmetric fill is Borel measurable. -/
theorem measurable_eigenvalue {n : ℕ} (i : Fin n) :
    Measurable (fun x : UpperEntries n => eigenvalue x i) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  change Measurable (fun x => (symmetricFill_isHermitian x).eigenvalues₀ (e.symm i))
  exact ((measurable_pi_apply (e.symm i)).comp measurable_subtype_coe).comp
    (measurable_orderedSpectrum n)

/-- `correlation`: integrating a bounded measurable test against the correlation measure gives
the expected sum over ordered tuples of distinct eigenvalue indices. -/
theorem integral_correlation {n k : ℕ} (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ]
    (F : (Fin k → ℝ) → ℝ) (hF : Measurable F) {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    (∫ a, F a ∂(correlation μ k)) =
      ∫ x, ∑ ι : Fin k ↪ Fin n, F (fun j => eigenvalue x (ι j)) ∂μ := by
  classical
  let spectra (ι : Fin k ↪ Fin n) (x : UpperEntries n) (j : Fin k) := eigenvalue x (ι j)
  have hmeas (ι : Fin k ↪ Fin n) : Measurable (spectra ι) :=
    Measurable.of_eval (fun j => measurable_eigenvalue (ι j))
  have hinteg (ι : Fin k ↪ Fin n) : Integrable F (Measure.map (spectra ι) μ) :=
    (integrable_const M).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hinteg_comp (ι : Fin k ↪ Fin n) : Integrable (fun x => F (spectra ι x)) μ :=
    (integrable_const M).mono' (hF.comp (hmeas ι)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hM (spectra ι x))
  change (∫ a, F a ∂(∑ ι, Measure.map (spectra ι) μ)) =
    ∫ x, ∑ ι, F (spectra ι x) ∂μ
  rw [integral_finsetSum_measure (fun ι _ => hinteg ι),
    integral_finsetSum _ (fun ι _ => hinteg_comp ι)]
  exact Finset.sum_congr rfl fun ι _ =>
    integral_map (hmeas ι).aemeasurable hF.aestronglyMeasurable

end LevyProbe
