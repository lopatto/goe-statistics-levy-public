module

public import Gaussian.InterpolationReferenceMeasure
import Mathlib.Algebra.Order.Floor.Semiring

/-! The central label cells recover the full continuous interval and its two endpoint atoms. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped BigOperators ENNReal

namespace LevyProbe

theorem pairwiseDisjoint_interpolationLabelInterval {n : ℕ} (p : ℝ) (lo hi : Fin n) :
    Pairwise (Disjoint on interpolationLabelInterval p lo hi) := by
  intro i j hij
  change Disjoint (interpolationLabelInterval p lo hi i) (interpolationLabelInterval p lo hi j)
  apply Set.disjoint_left.mpr
  intro x hI hJ
  have hI := hI.2
  have hJ := hJ.2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hab : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith only [hI.2, hJ.1, hab]
  · have hab : (j : ℝ)+1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith only [hJ.2, hI.1, hab]

theorem biUnion_interpolationLabelInterval {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (lo hi : Fin n) :
    (⋃ i ∈ Finset.Icc lo hi, interpolationLabelInterval p lo hi i) = Ico (lo : ℝ) (hi : ℝ) := by
  ext x
  simp only [mem_iUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨i, -, hi⟩
    exact hi.1
  · intro hx
    let k := ⌊x+p⌋₊
    have hxp : 0 ≤ x+p := add_nonneg ((by positivity : 0 ≤ (lo : ℝ)).trans hx.1) hp₀
    have hlo : lo.val ≤ k := (Nat.le_floor_iff hxp).2 (le_trans hx.1 (le_add_of_nonneg_right hp₀))
    have hhi : k < hi.val+1 := (Nat.floor_lt hxp).2 (by push_cast; linarith only [hx.2, hp₁])
    let i : Fin n := ⟨k, (Nat.lt_succ_iff.mp hhi).trans_lt hi.isLt⟩
    have hfloor₀ : (i : ℝ) ≤ x+p := Nat.floor_le hxp
    have hfloor₁ : x+p < (i : ℝ)+1 := Nat.lt_floor_add_one _
    exact ⟨i, ⟨hlo, Nat.lt_succ_iff.mp hhi⟩, hx,
      ⟨by linarith only [hfloor₀], by linarith only [hfloor₁]⟩⟩

theorem sum_interpolationLabelMeasure {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {lo hi : Fin n} (h : lo ≤ hi) :
    (∑ i ∈ Finset.Icc lo hi, interpolationLabelMeasure p lo hi i) =
      volume.restrict (Ico (lo : ℝ) (hi : ℝ)) +
        ENNReal.ofReal p • Measure.dirac (lo : ℝ) +
        ENNReal.ofReal (1-p) • Measure.dirac (hi : ℝ) := by
  classical
  have hUnion := Measure.restrict_biUnion_finset (μ := volume) (T := Finset.Icc lo hi)
    (fun i _ j _ hij => pairwiseDisjoint_interpolationLabelInterval p lo hi hij)
    (measurableSet_interpolationLabelInterval p lo hi)
  rw [biUnion_interpolationLabelInterval hp₀ hp₁,
    Measure.sum_coe_finset (Finset.Icc lo hi)
      (fun i => volume.restrict (interpolationLabelInterval p lo hi i))] at hUnion
  simp only [interpolationLabelMeasure, Finset.sum_add_distrib]
  rw [← hUnion, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [h]

/-- The physical reference separates into its continuously transported mass,
its two endpoint masses, and the exterior particles. -/
theorem interpolationReferenceMeasure_eq_mapped_labels_add_atoms {n : ℕ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi) {path : ℝ → ℝ}
    (hPath : Measurable path) (particles : Fin n → ℝ) :
    interpolationReferenceMeasure p lo hi path particles =
      (n : ℝ≥0∞)⁻¹ •
      ((volume.restrict (Ico (lo : ℝ) (hi : ℝ))).map path +
        ENNReal.ofReal p • Measure.dirac (path lo) +
        ENNReal.ofReal (1-p) • Measure.dirac (path hi) +
        ∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (particles i)) := by
  classical
  have hIndex (i : Fin n) : i ∈ Finset.Icc lo hi ↔ i ∈ Icc lo hi := by simp
  have hMap : (∑ i ∈ Finset.Icc lo hi, (interpolationLabelMeasure p lo hi i).map path) =
      (∑ i ∈ Finset.Icc lo hi, interpolationLabelMeasure p lo hi i).map path := by
    simp_rw [← Measure.mapₗ_apply_of_measurable hPath, map_sum]
  unfold interpolationReferenceMeasure interpolationSpectralCell
  rw [← Finset.smul_sum]
  congr 1
  simp_rw [← hIndex]
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
  simp only [Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  rw [hMap, sum_interpolationLabelMeasure hp₀ hp₁ h]
  simp [Measure.map_add _ _ hPath, Measure.map_smul _ hPath.aemeasurable,
    Measure.map_dirac' hPath]

end LevyProbe
