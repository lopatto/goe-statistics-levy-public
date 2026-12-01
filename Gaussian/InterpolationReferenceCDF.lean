module

public import Gaussian.InterpolationReferencePartition
import Mathlib.Order.Interval.Finset.Fin

/-! Exact unshifted cumulative mass of the interpolated label reference. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The full left cumulative mass at an interior label includes the exterior
particles and the left endpoint mass, so the rank offset stays (p). -/
theorem interpolationReferenceMeasure_real_Iio_path {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} {path : ℝ → ℝ}
    (hPath : Measurable path) (hStrict : StrictMonoOn path (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ) (hLeft : ∀ j < lo, particles j ≤ path lo)
    (hRight : ∀ j > hi, path hi ≤ particles j) {a : ℝ} (ha : a ∈ Ioo (lo : ℝ) (hi : ℝ)) :
    (interpolationReferenceMeasure p lo hi path particles).real (Iio (path a)) =
      (a+p)/(n : ℝ) := by
  classical
  have hlohi : (lo : ℝ) ≤ hi := ha.1.le.trans ha.2.le
  have hFin : lo ≤ hi := by exact_mod_cast hlohi
  have hA : a ∈ Icc (lo : ℝ) (hi : ℝ) := ⟨ha.1.le,ha.2.le⟩
  have hLA : path lo < path a := hStrict ⟨le_rfl,hlohi⟩ hA ha.1
  have hAR : path a < path hi := hStrict hA ⟨hlohi,le_rfl⟩ ha.2
  have hPreimage : path ⁻¹' Iio (path a) ∩ Ico (lo : ℝ) (hi : ℝ) = Ico (lo : ℝ) a := by
    ext x
    change (path x < path a ∧ ((lo : ℝ) ≤ x ∧ x < (hi : ℝ))) ↔ (lo : ℝ) ≤ x ∧ x < a
    constructor
    · rintro ⟨hxa,hx⟩
      exact ⟨hx.1,(hStrict.lt_iff_lt ⟨hx.1,hx.2.le⟩ hA).mp hxa⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨hStrict ⟨h₁,(h₂.trans ha.2).le⟩ hA h₂, h₁,h₂.trans ha.2⟩
  have hExterior :
      ((Finset.Icc lo hi)ᶜ.filter (fun j => particles j < path a)) = Finset.Iio lo := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_compl,Finset.mem_Icc,Finset.mem_Iio]
    constructor
    · rintro ⟨hj,hE⟩
      by_contra hJL
      exact (not_lt_of_ge ((hRight j (lt_of_not_ge fun hJ => hj ⟨le_of_not_gt hJL,hJ⟩)).trans'
        hAR.le)) hE
    · intro hj
      exact ⟨fun hJ => (not_lt_of_ge hJ.1) hj, (hLeft j hj).trans_lt hLA⟩
  have hOutside :
      (∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (particles i)) (Iio (path a)) = lo.val := by
    rw [sum_apply]
    simp only [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_apply, mem_Iio, Pi.one_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hExterior, Finset.sum_const,
      Fin.card_Iio, nsmul_one]
  rw [interpolationReferenceMeasure_eq_mapped_labels_add_atoms hp₀ hp₁ hFin hPath particles,
    Measure.real,smul_apply,smul_eq_mul]
  simp only [add_apply]
  rw [Measure.map_apply hPath measurableSet_Iio,Measure.restrict_apply (hPath measurableSet_Iio),
    hPreimage,Real.volume_Ico,smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem hLA,mul_one,
    smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem (show path hi ∉ Iio (path a) from not_lt_of_ge hAR.le),mul_zero,add_zero,hOutside]
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ha.1.le) hp₀]
  have hNonneg : 0 ≤ a-(lo : ℝ)+p := add_nonneg (sub_nonneg.mpr ha.1.le) hp₀
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _),
    ENNReal.toReal_ofReal hNonneg,ENNReal.toReal_natCast]
  ring

end LevyProbe
