module

public import Gaussian.InterpolationLabelCells

/-! The normalized interpolation reference and its particle Stieltjes estimate. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The interpolation reference uses a smoothed central segment and unchanged exterior atoms. -/
def interpolationReferenceMeasure {n : ℕ} (p : ℝ) (lo hi : Fin n)
    (path : ℝ → ℝ) (particles : Fin n → ℝ) : Measure ℝ :=
  ∑ i, interpolationSpectralCell p lo hi path particles i

theorem interpolationSpectralCell_univ {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (particles : Fin n → ℝ) (i : Fin n) :
    interpolationSpectralCell p lo hi path particles i univ = (n : ℝ≥0∞)⁻¹ := by
  unfold interpolationSpectralCell
  simp only [smul_apply, smul_eq_mul]
  by_cases hi : i ∈ Icc lo hi
  · rw [ite_eq_left hi, Measure.map_apply hPath MeasurableSet.univ, preimage_univ,
      interpolationLabelMeasure_univ hp₀ hp₁ h i hi, mul_one]
  · rw [ite_eq_right hi, Measure.dirac_apply_of_mem (mem_univ _), mul_one]

theorem isProbabilityMeasure_interpolationReferenceMeasure {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (particles : Fin n → ℝ) :
    IsProbabilityMeasure (interpolationReferenceMeasure p lo hi path particles) := by
  refine ⟨?_⟩
  have hn : 0 < n := Nat.zero_lt_of_lt lo.isLt
  unfold interpolationReferenceMeasure
  rw [sum_apply]
  simp_rw [interpolationSpectralCell_univ hp₀ hp₁ h hPath particles]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

/-- Every central cell is supported in the clipped label interval,
at label distance at most one from its particle. -/
theorem ae_mem_Icc_and_abs_sub_le_one_interpolationLabelMeasure {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i : Fin n} (hI : i ∈ Icc lo hi) :
    ∀ᵐ x ∂(interpolationLabelMeasure p lo hi i),
      x ∈ Icc (lo : ℝ) (hi : ℝ) ∧ |x-(i : ℝ)| ≤ 1 := by
  have hOrder : (lo : ℝ) ≤ hi := by exact_mod_cast le_trans hI.1 hI.2
  unfold interpolationLabelMeasure
  rw [ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (ae_restrict_mem (measurableSet_interpolationLabelInterval p lo hi i)).mono
    intro x hx
    exact ⟨⟨hx.1.1, hx.1.2.le⟩, abs_le.mpr
      ⟨by linarith only [hx.2.1, hp₁], by linarith only [hx.2.2, hp₀]⟩⟩
  · by_cases he : i = lo
    · subst i
      rw [ite_eq_left rfl]
      apply Measure.ae_smul_measure
      rw [ae_dirac_eq]
      simp [hOrder]
    · simp [he]
  · by_cases he : i = hi
    · subst i
      rw [ite_eq_left rfl]
      apply Measure.ae_smul_measure
      rw [ae_dirac_eq]
      simp [hOrder]
    · simp [he]

/-- A rank-matching error and the variation of the continuous interpolation
within one label cell give a direct bound against the normalized reference measure. -/
theorem norm_stieltjesVector_sub_interpolationReference_le {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (particles : Fin n → ℝ) {L b : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |path x-path y| ≤ L*|x-y|)
    (hb : 0 ≤ b) (hRanks : ∀ i ∈ Icc lo hi, |particles i-path i| ≤ b)
    {z : ℂ} (hz : 0 < z.im) (hbz : b+L ≤ z.im/2) :
    ‖stieltjesVector particles z -
        spectralMeasureStieltjes (interpolationReferenceMeasure p lo hi path particles) z‖ ≤
      (2*(b+L)/z.im)*(spectralMeasureStieltjes
        (interpolationReferenceMeasure p lo hi path particles) z).im := by
  have hn : 0 < n := Nat.zero_lt_of_lt lo.isLt
  unfold interpolationReferenceMeasure
  apply norm_stieltjesVector_sub_spectralMeasureStieltjes_le_of_cells hn _ _
    (interpolationSpectralCell_measureReal_univ hp₀ hp₁ h hPath particles) hz
    (add_nonneg hb hL) hbz
  intro i
  unfold interpolationSpectralCell
  apply Measure.ae_smul_measure
  by_cases hi' : i ∈ Icc lo hi
  · rw [ite_eq_left hi']
    have hI : (i : ℝ) ∈ Icc (lo : ℝ) (hi : ℝ) :=
      ⟨by exact_mod_cast hi'.1, by exact_mod_cast hi'.2⟩
    have hMeas : MeasurableSet {x : ℝ | |particles i-x| ≤ b+L} :=
      measurableSet_le ((continuous_const.sub continuous_id).abs.measurable) measurable_const
    apply (ae_map_iff hPath.aemeasurable hMeas).2
    apply (ae_mem_Icc_and_abs_sub_le_one_interpolationLabelMeasure hp₀ hp₁ hi').mono
    intro x hx
    calc
      |particles i-path x| ≤ |particles i-path i|+|path i-path x| := abs_sub_le _ _ _
      _ ≤ b+L*|(i : ℝ)-x| := add_le_add (hRanks i hi') (hLip _ hI _ hx.1)
      _ ≤ b+L := by
        rw [abs_sub_comm]
        exact add_le_add_right (mul_le_of_le_one_right hL hx.2) b
  · rw [ite_eq_right hi', ae_dirac_eq]
    simpa using add_nonneg hb hL

end LevyProbe
