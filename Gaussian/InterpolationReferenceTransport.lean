module

public import Gaussian.InterpolationReferencePartition
public import Gaussian.AffineSpectralMeasure
import Mathlib.MeasureTheory.Function.Floor

/-! A fixed label probability space for all affine interpolation parameters. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The starting transport equals the smooth map on the central interval.
At each exterior integer it takes the position of the corresponding particle. -/
def interpolationExtendedPath {n : ℕ} (lo hi : Fin n) (path : ℝ → ℝ)
    (particles : Fin n → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Icc (lo : ℝ) (hi : ℝ) then path x
  else if h : ⌊x⌋₊ < n then particles ⟨⌊x⌋₊,h⟩ else 0

theorem measurable_interpolationExtendedPath {n : ℕ} (lo hi : Fin n)
    {path : ℝ → ℝ} (hPath : Measurable path) (particles : Fin n → ℝ) :
    Measurable (interpolationExtendedPath lo hi path particles) := by
  apply hPath.ite measurableSet_Icc
  exact (measurable_of_countable (fun k : ℕ => if hk : k < n then particles ⟨k,hk⟩ else 0)).comp
    Nat.measurable_floor

theorem interpolationExtendedPath_of_mem {n : ℕ} {lo hi : Fin n} (path : ℝ → ℝ)
    (particles : Fin n → ℝ) {x : ℝ} (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
    interpolationExtendedPath lo hi path particles x = path x := by
  simp [interpolationExtendedPath,hx]

theorem interpolationExtendedPath_rank_of_notMem {n : ℕ} {lo hi : Fin n} (path : ℝ → ℝ)
    (particles : Fin n → ℝ) {i : Fin n} (hi' : i ∉ Icc lo hi) :
    interpolationExtendedPath lo hi path particles i = particles i := by
  have he : (i : ℝ) ∉ Icc (lo : ℝ) (hi : ℝ) := by
    intro h
    exact hi' ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  simp only [interpolationExtendedPath,ite_eq_right he]
  change (if h : ⌊(i.val:ℝ)⌋₊ < n then particles ⟨⌊(i.val:ℝ)⌋₊,h⟩ else 0) = _
  simp only [Nat.floor_natCast, dite_eq_left i.isLt]

/-- The fixed probability law of real labels before their positions are assigned. -/
def interpolationBaseLabelMeasure {n : ℕ} (p : ℝ) (lo hi : Fin n) : Measure ℝ :=
  interpolationReferenceMeasure p lo hi id (fun i => (i : ℝ))

theorem isProbabilityMeasure_interpolationBaseLabelMeasure {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi) :
    IsProbabilityMeasure (interpolationBaseLabelMeasure p lo hi) :=
  isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h measurable_id
    (fun i => (i : ℝ))

theorem map_interpolationBaseLabelMeasure {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (particles : Fin n → ℝ) :
    (interpolationBaseLabelMeasure p lo hi).map (interpolationExtendedPath lo hi path particles) =
      interpolationReferenceMeasure p lo hi path particles := by
  classical
  let φ := interpolationExtendedPath lo hi path particles
  have hφ : Measurable φ := measurable_interpolationExtendedPath lo hi hPath particles
  have hlohi : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h
  have hMapCont : (volume.restrict (Ico (lo : ℝ) (hi : ℝ))).map φ =
      (volume.restrict (Ico (lo : ℝ) (hi : ℝ))).map path :=
    Measure.map_congr ((ae_restrict_mem measurableSet_Ico).mono fun x hx =>
      interpolationExtendedPath_of_mem path particles ⟨hx.1,hx.2.le⟩)
  have hMapAtoms :
      (∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (i : ℝ)).map φ =
        ∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (particles i) := by
    rw [← Measure.mapₗ_apply_of_measurable hφ, map_sum]
    apply Finset.sum_congr rfl
    intro i hi'
    rw [Measure.mapₗ_apply_of_measurable hφ, Measure.map_dirac' hφ]
    have hAt : φ i = particles i :=
      interpolationExtendedPath_rank_of_notMem path particles (by simpa using hi')
    rw [hAt]
  unfold interpolationBaseLabelMeasure
  rw [interpolationReferenceMeasure_eq_mapped_labels_add_atoms hp₀ hp₁ h measurable_id,
    interpolationReferenceMeasure_eq_mapped_labels_add_atoms hp₀ hp₁ h hPath particles]
  change ( _ : Measure ℝ).map φ = _
  simp only [Measure.map_id, id_eq, Measure.map_smul _ hφ.aemeasurable, Measure.map_add _ _ hφ]
  rw [hMapCont,hMapAtoms]
  simp only [Measure.map_dirac' hφ]
  have hLow : φ lo = path lo := interpolationExtendedPath_of_mem path particles ⟨le_rfl,hlohi⟩
  have hHigh : φ hi = path hi := interpolationExtendedPath_of_mem path particles ⟨hlohi,le_rfl⟩
  rw [hLow,hHigh]

theorem affineSpectralPosition_interpolationExtendedPath {n : ℕ} (lo hi : Fin n)
    (base speed : ℝ → ℝ) (v d : Fin n → ℝ) (a : ℝ) :
    affineSpectralPosition (interpolationExtendedPath lo hi base v)
      (interpolationExtendedPath lo hi speed d) a =
      interpolationExtendedPath lo hi (affineSpectralPosition base speed a)
        (affineSpectralPosition v d a) := by
  ext x
  unfold affineSpectralPosition interpolationExtendedPath
  split_ifs <;> simp

theorem interpolationReferenceMeasure_eq_map_affine {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi) {base speed : ℝ → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed) (v d : Fin n → ℝ) (a : ℝ) :
    interpolationReferenceMeasure p lo hi (affineSpectralPosition base speed a)
      (affineSpectralPosition v d a) =
      (interpolationBaseLabelMeasure p lo hi).map
        (affineSpectralPosition (interpolationExtendedPath lo hi base v)
          (interpolationExtendedPath lo hi speed d) a) := by
  rw [affineSpectralPosition_interpolationExtendedPath]
  exact (map_interpolationBaseLabelMeasure hp₀ hp₁ h
    (measurable_affineSpectralPosition hBase hSpeed a) _).symm

end LevyProbe
