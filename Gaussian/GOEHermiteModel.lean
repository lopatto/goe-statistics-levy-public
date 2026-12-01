module

public import Gaussian.GOEAtomMarginal
public import Gaussian.GOEOrderedDensity
public import Gaussian.GOESortedDensity
import Gaussian.GOEMeasureNormalize

/-! The unordered Gaussian orthogonal oscillator model and its sorted law. -/

@[expose] public section

noncomputable section

open Equiv Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The GOE Hermite weight is invariant under permutations of coordinates. -/
theorem goeHermiteWeight_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Perm (Fin n)) :
    goeHermiteWeight n (x ∘ σ) = goeHermiteWeight n x := by
  have h : hermiteEvaluationMatrix n (x ∘ σ) = (hermiteEvaluationMatrix n x).submatrix id σ := rfl
  unfold goeHermiteWeight
  rw [h]
  exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) σ _

/-- The oscillator partition is positive at every size. -/
theorem goeAbsHermitePartition_pos (n : ℕ) : 0 < goeAbsHermitePartition n volume := by
  obtain ⟨c, hc, hdet⟩ := hermiteEvaluationMatrix_det_eq_pos_mul_vandermonde n
  let a (i : Fin n) : ℝ := i.val
  have ha : StrictMono a := fun i j hij => Nat.cast_lt.mpr hij
  have hGauss : 0 < ∏ i, decimationGaussian (a i) := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hV : 0 < (Matrix.vandermonde a).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      sub_pos.mpr (ha (Finset.mem_Ioi.mp hj))
  change 0 < ∫ x, goeHermiteWeight n x
  refine integral_pos_of_integrable_nonneg_ne_zero (continuous_goeHermiteWeight n)
    (integrable_goeHermiteWeight n) (goeHermiteWeight_nonneg n) (x := a) ?_
  rw [goeHermiteWeight, hdet]
  exact (abs_pos.mpr (mul_pos hc (mul_pos hGauss hV)).ne').ne'

/-- Normalized unordered GOE oscillator density. -/
def goeHermiteDensity (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  goeHermiteWeight n x / goeAbsHermitePartition n volume

private theorem goeHermiteDensity_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ goeHermiteDensity n x :=
  div_nonneg (goeHermiteWeight_nonneg n x) (goeAbsHermitePartition_pos n).le

private theorem measurable_goeHermiteDensity (n : ℕ) : Measurable (goeHermiteDensity n) :=
  (continuous_goeHermiteWeight n).measurable.div_const _

/-- Probability measure of the unordered GOE oscillator coordinates. -/
def goeHermiteModel (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.withDensity fun x => ENNReal.ofReal (goeHermiteDensity n x)

instance goeHermiteModel_probability (n : ℕ) : IsProbabilityMeasure (goeHermiteModel n) := by
  have hInt : Integrable (goeHermiteDensity n) :=
    (integrable_goeHermiteWeight n).div_const _
  have hOne : (∫ x, goeHermiteDensity n x) = 1 := by
    unfold goeHermiteDensity
    rw [integral_div]
    exact div_self (goeAbsHermitePartition_pos n).ne'
  constructor
  rw [goeHermiteModel, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (goeHermiteDensity_nonneg n)),
    hOne, ENNReal.ofReal_one]

/-- Integrating a test against the GOE Hermite model divides the weighted
integral by the actual partition. -/
theorem integral_goeHermiteModel (n : ℕ) (g : (Fin n → ℝ) → ℝ) :
    (∫ x, g x ∂goeHermiteModel n) =
      (∫ x, g x * goeHermiteWeight n x) / goeAbsHermitePartition n volume := by
  rw [goeHermiteModel, integral_withDensity_eq_integral_toReal_smul
    (measurable_goeHermiteDensity n).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (goeHermiteDensity_nonneg n x), smul_eq_mul, goeHermiteDensity]
  ring

/-- On increasing tuples the absolute Hermite determinant is a fixed positive
multiple of the GOE eigenvalue weight. -/
private theorem goeHermiteWeight_eq_pos_mul_ordered (n : ℕ) :
    ∃ c > 0, ∀ x ∈ Rigidity.chamber n, goeHermiteWeight n x = c * goeOscillatorWeight x := by
  obtain ⟨c, hc, hdet⟩ := hermiteEvaluationMatrix_det_eq_pos_mul_vandermonde n
  refine ⟨c, hc, fun x hx => ?_⟩
  have hV : 0 ≤ (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      sub_nonneg.mpr ((show StrictMono x from hx).monotone (Finset.mem_Ioi.mp hj).le)
  unfold goeHermiteWeight
  rw [hdet, goeOscillatorWeight_eq_vandermondeGaussians]
  exact abs_of_nonneg (mul_nonneg hc.le
    (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) hV))

/-- `universalityperturbation2`: sorting the normalized unordered Hermite
model gives exactly the positive-size ascending GOE oscillator law. -/
theorem map_goeHermiteModel_sortDistinctTuple {n : ℕ} (hn : 0 < n) :
    (goeHermiteModel n).map sortDistinctTuple = orderedGoeOscillatorLaw n := by
  let h (x : Fin n → ℝ) := ENNReal.ofReal (goeHermiteDensity n x)
  let g (x : Fin n → ℝ) := ENNReal.ofReal (goeOscillatorWeight x)
  let μ := (volume : Measure (Fin n → ℝ)).restrict (Rigidity.chamber n)
  have hh : Measurable h := (measurable_goeHermiteDensity n).ennreal_ofReal
  have hg : Measurable g := (measurable_goeOscillatorWeight n).ennreal_ofReal
  have hSum : (fun z => ∑ σ : Perm (Fin n), h (z ∘ σ.symm)) = (n.factorial : ℝ≥0∞) • h := by
    funext z
    have hs (σ : Perm (Fin n)) : h (z ∘ σ.symm) = h z := by
      unfold h goeHermiteDensity
      rw [goeHermiteWeight_comp_perm]
    simp_rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨c, hc, hWeight⟩ := goeHermiteWeight_eq_pos_mul_ordered n
  let b := ENNReal.ofReal (c / goeAbsHermitePartition n volume)
  have hb : 0 ≤ c / goeAbsHermitePartition n volume :=
    div_nonneg hc.le (goeAbsHermitePartition_pos n).le
  have hChamber : μ.withDensity h = b • μ.withDensity g := by
    rw [← withDensity_smul b hg]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (Rigidity.isOpen_chamber n).measurableSet] with x hx
    change ENNReal.ofReal (goeHermiteDensity n x) = b * ENNReal.ofReal (goeOscillatorWeight x)
    rw [goeHermiteDensity, hWeight x hx, ← div_mul_eq_mul_div]
    exact ENNReal.ofReal_mul hb
  have hModel : (goeHermiteModel n).map sortDistinctTuple =
      ((n.factorial : ℝ≥0∞) * b) • μ.withDensity g := by
    change (volume.withDensity h).map sortDistinctTuple = _
    rw [map_sortDistinctTuple_withDensity hh, hSum, withDensity_smul _ hh, hChamber, mul_smul]
  obtain ⟨a, ha⟩ := orderedGoeOscillatorLaw_eq_smul_density hn
  rw [orderedGoeDensity, withDensity_indicator (Rigidity.isOpen_chamber n).measurableSet] at ha
  let _ : IsProbabilityMeasure ((goeHermiteModel n).map sortDistinctTuple) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sortDistinctTuple n).aemeasurable).2 inferInstance
  exact probabilityMeasure_eq_of_smul_same hModel ha

end LevyProbe
