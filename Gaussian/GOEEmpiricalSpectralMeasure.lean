module

public import Gaussian.GOEGlobalCountDiscrepancy
public import Gaussian.GOEInterlacing

/-! Empirical measures for the actual spectral enumeration and the GOE count event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace LevyProbe

/-- The normalized spectral counting measure, with multiplicities. -/
def empiricalSpectralMeasure {n : ℕ} (M : UpperEntries n) : Measure ℝ :=
  ((n : ℝ≥0∞)⁻¹) • (∑ i : Fin n, Measure.dirac (eigenvalue M i))

theorem empiricalSpectralMeasure_univ {n : ℕ} (hn : 0 < n) (M : UpperEntries n) :
    empiricalSpectralMeasure M univ = 1 := by
  classical
  rw [empiricalSpectralMeasure, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

instance isProbabilityMeasure_empiricalSpectralMeasure {n : ℕ} [NeZero n] (M : UpperEntries n) :
    IsProbabilityMeasure (empiricalSpectralMeasure M) :=
  ⟨empiricalSpectralMeasure_univ (Nat.pos_of_ne_zero (NeZero.ne n)) M⟩

/-- Integrating against the empirical spectral law gives the normalized spectral sum. -/
theorem integral_empiricalSpectralMeasure {n : ℕ} (M : UpperEntries n)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (f : ℝ → B) :
    (∫ y, f y ∂empiricalSpectralMeasure M) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, f (eigenvalue M i) := by
  classical
  have hInt (i : Fin n) : Integrable f (Measure.dirac (eigenvalue M i)) := integrable_dirac (by simp)
  rw [empiricalSpectralMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun i _ => hInt i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_dirac f (eigenvalue M i)

private theorem coordinateCount_eigenvalue_eq_sorted {n : ℕ} (M : UpperEntries n) (s : Set ℝ) :
    coordinateCount s (eigenvalue M) = coordinateCount s (sortedEigenvalue M) := by
  have h := coordinateCount_comp_equiv s (sortedEigenvalue M) (eigenvalueReindex n)
  have he : sortedEigenvalue M ∘ eigenvalueReindex n = eigenvalue M :=
    funext fun i => sortedEigenvalue_reindex M i
  rwa [he] at h

/-- Each measurable spectral count is the mass of the corresponding set under
the empirical law multiplied by the dimension. -/
theorem empiricalSpectralMeasure_real_apply {n : ℕ} (M : UpperEntries n) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (empiricalSpectralMeasure M).real s =
      (n : ℝ)⁻¹ * (coordinateCount s (sortedEigenvalue M) : ℝ) := by
  classical
  have hCount : (∑ i : Fin n, Measure.dirac (eigenvalue M i)) s =
      (coordinateCount s (eigenvalue M) : ℝ≥0∞) := by
    rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype, coordinateCount_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.dirac_apply' _ hs]
    by_cases hi : eigenvalue M i ∈ s <;> simp [hi]
  rw [Measure.real, empiricalSpectralMeasure, smul_apply, smul_eq_mul, hCount,
    coordinateCount_eigenvalue_eq_sorted, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem empiricalSpectralMeasure_real_Iio {n : ℕ} (M : UpperEntries n) (x : ℝ) :
    (empiricalSpectralMeasure M).real (Iio x) =
      (n : ℝ)⁻¹ * (coordinateCount (Iio x) (sortedEigenvalue M) : ℝ) :=
  empiricalSpectralMeasure_real_apply M measurableSet_Iio

theorem empiricalSpectralMeasure_real_Iic {n : ℕ} (M : UpperEntries n) (x : ℝ) :
    (empiricalSpectralMeasure M).real (Iic x) =
      (n : ℝ)⁻¹ * (coordinateCount (Iic x) (sortedEigenvalue M) : ℝ) :=
  empiricalSpectralMeasure_real_apply M measurableSet_Iic

private theorem abs_empiricalSpectralMeasure_real_sub_semicircle_of_count {n : ℕ}
    (hn : 0 < n) (M : UpperEntries n) {s : Set ℝ} (hs : MeasurableSet s) {G ξ : ℝ}
    (hCount : |(coordinateCount s (sortedEigenvalue M) : ℝ) - (n : ℝ) * G| ≤ (n : ℝ) ^ ξ) :
    |(empiricalSpectralMeasure M).real s - G| ≤ (n : ℝ) ^ (ξ - 1) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [empiricalSpectralMeasure_real_apply M hs,
    show G = (n : ℝ)⁻¹ * ((n : ℝ) * G) by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul],
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  refine (mul_le_mul_of_nonneg_left hCount (inv_pos.mpr hN).le).trans_eq ?_
  rw [← Real.rpow_neg_one, ← Real.rpow_add hN]
  congr 1
  ring

/-- With arbitrary polynomially small exceptional probability, the empirical
spectral CDF agrees with the semicircle CDF within `n^(ξ-1)` at every energy. -/
theorem eventually_exists_goe_empiricalSpectralMeasure_CDF_discrepancy_le {ξ : ℝ}
    (hξ : 0 < ξ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ G : Set (UpperEntries n), MeasurableSet G ∧
      (goe n).real Gᶜ ≤ (n : ℝ) ^ (-D) ∧
      ∀ M ∈ G, ∀ E : ℝ, let S := ∫ x in Iio E, semicircleDensity x
        |(empiricalSpectralMeasure M).real (Iio E) - S| ≤ (n : ℝ) ^ (ξ - 1) ∧
        |(empiricalSpectralMeasure M).real (Iic E) - S| ≤ (n : ℝ) ^ (ξ - 1) := by
  filter_upwards [eventually_exists_goe_global_count_discrepancy_le hξ D, eventually_gt_atTop (0 : ℕ)]
    with n hGood hn
  obtain ⟨G, hG, hTail, hCount⟩ := hGood
  refine ⟨G, hG, hTail, fun M hM E => ?_⟩
  exact ⟨abs_empiricalSpectralMeasure_real_sub_semicircle_of_count hn M measurableSet_Iio (hCount M hM E).1,
    abs_empiricalSpectralMeasure_real_sub_semicircle_of_count hn M measurableSet_Iic (hCount M hM E).2⟩

end LevyProbe
