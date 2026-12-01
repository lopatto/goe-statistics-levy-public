module

public import Gaussian.TruncatedCauchyLabelPrimitive
public import Gaussian.CauchyGridMass
public import Gaussian.ShortRangeAnnularIndices
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! Discrete support size and amplitude of the mesoscopic primitive. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A centered flat-grid window of physical radius `R` contains at most
`2*R/mesh+1` sites, including its center. -/
theorem card_flatParticleGrid_centered_window_le {n : ℕ} (left : ℝ) {mesh R : ℝ}
    (hMesh : 0 < mesh) (hR : 0 ≤ R) (center : Fin n) :
    ((Finset.univ.filter (fun j : Fin n =>
      |flatParticleGrid left mesh j-flatParticleGrid left mesh center| ≤ R)).card : ℝ) ≤
      2*R/mesh+1 := by
  let radius : ℕ := ⌊R/mesh⌋₊
  let sites := Finset.univ.filter (fun j : Fin n =>
    |flatParticleGrid left mesh j-flatParticleGrid left mesh center| ≤ R)
  let window := Finset.univ.filter (fun j : Fin n => Nat.dist center.val j.val ≤ radius)
  have hSubset : sites ⊆ window := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    change |flatParticleGrid left mesh j-flatParticleGrid left mesh center| ≤ R at h
    rw [abs_flatParticleGrid_sub left mesh hMesh.le j center, Nat.dist_comm] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
    exact (le_div_iff₀ hMesh).mpr (by simpa only [mul_comm] using h)
  have hCenter : center ∈ window := by simp [window]
  have hErase : window.erase center = Finset.univ.filter
      (fun j : Fin n => j ≠ center ∧ Nat.dist center.val j.val ≤ radius) := by
    ext j
    simp only [window, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  have hCount := card_shortRange_neighbors_le center radius
  rw [← hErase, Finset.card_erase_of_mem hCenter] at hCount
  have hCard : sites.card ≤ 2*radius+1 := (Finset.card_le_card hSubset).trans (by omega)
  have hReal : (sites.card : ℝ) ≤ 2*(radius : ℝ)+1 := by exact_mod_cast hCard
  have hFloor : (radius : ℝ) ≤ R/mesh := Nat.floor_le (div_nonneg hR hMesh.le)
  change (sites.card : ℝ) ≤ _
  linarith only [hReal, hFloor, show 2*R/mesh = 2*(R/mesh) by ring]

/-- `universalityperturbation2`: the primitive amplitude in LSY v4 (7.14)
is controlled by the displacement divided by the mesh. Each active segment
only needs to remain within one kernel time of its flat reference site. -/
theorem exists_abs_sum_cutoffShiftPrimitive_label_le_of_rigidity {density : ℝ≥0}
    (hDensity : 0 < density) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (time cutoff : ℝ≥0) (left mesh D : ℝ)
      (sites : Finset (Fin n)) (χ : ℝ → ℝ) (x a : Fin n → ℝ),
      0 < time → time ≤ cutoff → 0 < mesh → mesh ≤ (time : ℝ) → 0 ≤ D →
      Continuous χ → (∀ u, |χ u| ≤ 1) →
      (∀ j ∈ sites, |x j-a j| ≤ D) →
      (∀ j ∈ sites, |a j-flatParticleGrid left mesh j|+|x j-a j| ≤ (time : ℝ)) →
      |∑ j ∈ sites, (cutoffShiftPrimitive χ (truncatedCauchyLabelDensity time density cutoff) (x j)-
        cutoffShiftPrimitive χ (truncatedCauchyLabelDensity time density cutoff) (a j))| ≤ C*D/mesh := by
  obtain ⟨C₀, hC₀, hProfile⟩ := exists_truncatedCauchyLabelDensity_le_time_profile hDensity
  refine ⟨6*C₀*Real.pi, by positivity, ?_⟩
  intro n time cutoff left mesh D sites χ x a hTime hTimeCutoff hMesh hMeshTime hD hχ hχBound hDisp hNear
  let p := truncatedCauchyLabelDensity time density cutoff
  let K := cauchyPDFReal 0 time
  let g := flatParticleGrid (n := n) left mesh
  let G := cutoffShiftPrimitive χ p
  have hCutoff := hTime.trans_le hTimeCutoff
  have ht : 0 < (time : ℝ) := hTime
  have hp := (contDiff_truncatedCauchyLabelDensity hTime hDensity hCutoff).continuous
  have hp₀ := (truncatedCauchyLabelDensity_mass hTime hDensity hCutoff).1
  have hK₀ (v : ℝ) : 0 ≤ K v := (cauchyPDF_pos 0 hTime.ne' v).le
  have hEnvelope (v : ℝ) : p v ≤ C₀*Real.pi*K v := by
    refine (hProfile time cutoff v hTime hTimeCutoff).trans_eq ?_
    dsimp only [K]
    rw [cauchyPDFReal_def, sub_zero]
    field_simp [Real.pi_ne_zero]
  have hLocal (j : Fin n) (hj : j ∈ sites) : |G (x j)-G (a j)| ≤ 3*C₀*Real.pi*D*K (g j) := by
    have hEq := cutoffShiftPrimitive_add_sub_eq_intervalIntegral hχ hp (a j) (x j-a j)
    rw [show a j+(x j-a j) = x j by ring] at hEq
    have hPoint (u : ℝ) (hu : u ∈ uIoc 0 (x j-a j)) :
        ‖χ (a j+u)*p (a j+u)‖ ≤ 3*C₀*Real.pi*K (g j) := by
      have hu' : |u| ≤ |x j-a j| := by
        simpa only [sub_zero] using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)
      have hDist : |(a j+u)-g j| ≤ (time : ℝ) := by
        rw [show a j+u-g j = (a j-g j)+u by ring]
        exact (abs_add_le _ _).trans ((add_le_add_right hu' _).trans (hNear j hj))
      have hCmp := cauchyPDFReal_le_three_mul_of_abs_sub_le hTime (a j+u) (g j) hDist
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₀ _)]
      calc
        _ ≤ p (a j+u) := mul_le_of_le_one_left (hp₀ _) (hχBound _)
        _ ≤ C₀*Real.pi*K (a j+u) := hEnvelope _
        _ ≤ C₀*Real.pi*(3*K (g j)) := mul_le_mul_of_nonneg_left hCmp (by positivity)
        _ = _ := by ring
    change |cutoffShiftPrimitive χ p (x j)-cutoffShiftPrimitive χ p (a j)| ≤ _
    rw [hEq, ← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
    rw [sub_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hDisp j hj) ?_).trans_eq (by ring))
    exact mul_nonneg (by positivity) (hK₀ _)
  have hGrid := mesh_mul_sum_cauchyPDFReal_flat_le (n := n) hTime 0 left hMesh.le
  simp only [sub_zero] at hGrid
  have hAll : (∑ j : Fin n, K (g j)) ≤ 2/mesh := by
    apply (le_div_iff₀ hMesh).mpr
    rw [mul_comm]
    exact hGrid.trans (by linarith only [(div_le_one ht).mpr hMeshTime])
  have hSubset : (∑ j ∈ sites, K (g j)) ≤ ∑ j : Fin n, K (g j) := by
    have hOutside : 0 ≤ ∑ j ∈ Finset.univ \ sites, K (g j) :=
      Finset.sum_nonneg fun j _ => hK₀ (g j)
    exact (le_add_of_nonneg_left hOutside).trans_eq (Finset.sum_sdiff (Finset.subset_univ sites))
  change |∑ j ∈ sites, (G (x j)-G (a j))| ≤ _
  calc
    _ ≤ ∑ j ∈ sites, |G (x j)-G (a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ sites, 3*C₀*Real.pi*D*K (g j) := Finset.sum_le_sum hLocal
    _ = (3*C₀*Real.pi*D)*(∑ j ∈ sites, K (g j)) := by rw [Finset.mul_sum]
    _ ≤ (3*C₀*Real.pi*D)*(2/mesh) := mul_le_mul_of_nonneg_left (hSubset.trans hAll) (by positivity)
    _ = _ := by ring

end LevyProbe
