module

public import Gaussian.ActualInterpolationPoissonUpper
public import Gaussian.InterpolationReferenceCDFLocalized
public import Gaussian.InterpolationReferenceTransport

/-! The actual mixed initial center has the intended exact full-left rank. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- On the continuous central label segment the actual mixed initial law
has no atoms and the exact finite-rank normalization is the full left mass. -/
theorem interpolationReferenceMeasure_real_Iic_path_of_exterior_separation
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hQ : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hD : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x)
    (hPos : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), 0 < deriv ψ x)
    (particles : Fin n → ℝ) {a : ℝ} (ha : a ∈ Ioo (lo : ℝ) (hi : ℝ))
    (hLeft : ∀ i < lo, particles i < ψ a) (hRight : ∀ i > hi, ψ a < particles i) :
    let μ := interpolationReferenceMeasure p lo hi ψ particles
    μ {ψ a} = 0 ∧ μ.real (Iic (ψ a)) = (a+p)/(n : ℝ) := by
  intro μ
  let transport := interpolationExtendedPath lo hi ψ particles
  have hEq : (interpolationBaseLabelMeasure p lo hi).map transport = μ :=
    map_interpolationBaseLabelMeasure hp₀ hp₁ h.le hQ particles
  have hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)) :=
    fun _ hx => interpolationExtendedPath_of_mem ψ particles hx
  have hPhys : ψ a ∈ Ioo (ψ lo) (ψ hi) := by
    have hLe : (lo : ℝ) ≤ hi := ha.1.le.trans ha.2.le
    exact ⟨hS (left_mem_Icc.mpr hLe) (Ioo_subset_Icc_self ha) ha.1,
      hS (Ioo_subset_Icc_self ha) (right_mem_Icc.mpr hLe) ha.2⟩
  have hOut (i : Fin n) (hi' : i ∉ Icc lo hi) : transport i ≠ ψ a := by
    change interpolationExtendedPath lo hi ψ particles (i : ℝ) ≠ ψ a
    rw [interpolationExtendedPath_rank_of_notMem ψ particles hi']
    have hi'' : ¬ (lo ≤ i ∧ i ≤ hi) := hi'
    by_cases hL : i < lo
    · exact (hLeft i hL).ne
    · exact (hRight i (lt_of_not_ge fun hle => hi'' ⟨le_of_not_gt hL,hle⟩)).ne'
  have hAtom : μ {ψ a} = 0 := by
    rw [← hEq]
    exact interpolationBaseLabelMeasure_map_singleton_zero hp₀ hp₁ h
      (measurable_interpolationExtendedPath lo hi hQ particles) hC hS hSame hD hPos hPhys hOut
  have hMass := interpolationReferenceMeasure_real_Iio_path_of_exterior_separation hp₀ hp₁ hQ hS
    particles ha hLeft (fun i hi' => (hRight i hi').le)
  have hI : Iic (ψ a) = Iio (ψ a) ∪ {ψ a} := by
    ext x
    exact le_iff_lt_or_eq
  have hDis : Disjoint (Iio (ψ a)) ({ψ a} : Set ℝ) := by
    rw [disjoint_singleton_right]
    exact lt_irrefl _
  refine ⟨hAtom,?_⟩
  rw [hI,Measure.real,measure_union hDis (measurableSet_singleton _),hAtom,add_zero]
  exact hMass

end LevyProbe
