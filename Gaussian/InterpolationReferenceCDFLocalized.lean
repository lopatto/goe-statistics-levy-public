module

public import Gaussian.InterpolationReferenceCDF

/-! Exact interpolation ranks even when exterior atoms overlap the ends of the smoothed interval. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The full mass at an interior label only needs separation of the exterior
particles from that energy, rather than separation from the endpoint energies. -/
theorem interpolationReferenceMeasure_real_Iio_path_of_exterior_separation
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n}
    {path : ℝ → ℝ} (hPath : Measurable path) (hStrict : StrictMonoOn path (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ) {a : ℝ} (ha : a ∈ Ioo (lo : ℝ) (hi : ℝ))
    (hLeft : ∀ j < lo, particles j < path a) (hRight : ∀ j > hi, path a ≤ particles j) :
    (interpolationReferenceMeasure p lo hi path particles).real (Iio (path a)) =
      (a+p)/(n : ℝ) := by
  classical
  let clipped := fun j : Fin n => if j < lo then min (particles j) (path lo)
    else if hi < j then max (particles j) (path hi) else particles j
  have hlohi : lo ≤ hi := by exact_mod_cast ha.1.le.trans ha.2.le
  have hcL (j : Fin n) (hj : j < lo) : clipped j ≤ path lo := by
    rw [show clipped j = min (particles j) (path lo) by simp [clipped,hj]]
    exact min_le_right _ _
  have hcR (j : Fin n) (hj : hi < j) : path hi ≤ clipped j := by
    have hLo : ¬j < lo := not_lt_of_ge (hlohi.trans hj.le)
    rw [show clipped j = max (particles j) (path hi) by simp [clipped,hLo,hj]]
    exact le_max_right _ _
  have hAtom :
      (∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (particles i)) (Iio (path a)) =
      (∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (clipped i)) (Iio (path a)) := by
    rw [sum_apply,sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have hOut : ¬ (lo ≤ j ∧ j ≤ hi) := by simpa using hj
    rw [Measure.dirac_apply' _ measurableSet_Iio,Measure.dirac_apply' _ measurableSet_Iio]
    by_cases hLj : j < lo
    · have hPc : particles j ∈ Iio (path a) := hLeft j hLj
      have hCl : clipped j ∈ Iio (path a) := by
        have hj' : clipped j = min (particles j) (path lo) := by simp [clipped,hLj]
        rw [hj']
        exact (min_le_left _ _).trans_lt hPc
      rw [Set.indicator_of_mem hPc,Set.indicator_of_mem hCl]
      rfl
    · have hRj : hi < j := lt_of_not_ge (fun hj' => hOut ⟨le_of_not_gt hLj,hj'⟩)
      have hPc : particles j ∉ Iio (path a) := not_lt_of_ge (hRight j hRj)
      have hCl : clipped j ∉ Iio (path a) := by
        have hj' : clipped j = max (particles j) (path hi) := by simp [clipped,hLj,hRj]
        rw [hj']
        exact not_lt_of_ge ((hRight j hRj).trans (le_max_left _ _))
      rw [Set.indicator_of_notMem hPc,Set.indicator_of_notMem hCl]
  have hM :
      (interpolationReferenceMeasure p lo hi path particles).real (Iio (path a)) =
      (interpolationReferenceMeasure p lo hi path clipped).real (Iio (path a)) := by
    rw [interpolationReferenceMeasure_eq_mapped_labels_add_atoms hp₀ hp₁ hlohi hPath particles,
      interpolationReferenceMeasure_eq_mapped_labels_add_atoms hp₀ hp₁ hlohi hPath clipped]
    simp only [Measure.real,smul_apply,smul_eq_mul,add_apply,hAtom]
  rw [hM]
  exact interpolationReferenceMeasure_real_Iio_path hp₀ hp₁ hPath hStrict clipped hcL hcR ha

end LevyProbe
