module

public import Gaussian.ShortRangeComparisonActualBlockMass
public import Gaussian.ShortRangeCutoffEndpointSquareWindow
public import Gaussian.ShortRangeEndpointObservationEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual selected kernel at any endpoint of the fixed time comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the actual masked kernel at an
arbitrary endpoint is transferred from the same long squared-average
window. Uniform last-step peak and tail estimates give its summable
row majorant and the omitted row mass. -/
theorem abs_shortRangeActualKernel_entry_sub_cutoffDensity_le_of_average
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position : ℝ → Ω → Fin n → ℝ) (left right cutoffRadius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (ω : Ω) (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPosition : ∀ t : Icc (0 : ℝ) last, position t.val ω = path ω t)
    (row source : Fin n) {radius : ℕ} (hRadius : 0 < radius) (origin : ℝ) {mesh N : ℝ}
    (hMesh : 0 ≤ mesh) (hN : 0 < N) {density cutoff : ℝ≥0} (hDensity : 0 < density)
    {T t₂ averageStart averageEnd R peak tail avgSq M M' : ℝ}
    (h₂ : 0 < t₂) (hStart : 0 < averageStart) (hFirst : averageStart ≤ T - 2 * t₂)
    (hEnd : T - t₂ ≤ averageEnd) (hAverageLast : averageEnd ≤ last) (hT : T ≤ last)
    (hCutoff : T ≤ (cutoff : ℝ)) (hR : 0 ≤ R) (hPeak₀ : 0 ≤ peak) (hTail₀ : 0 ≤ tail)
    (hGuard : 2 * R * (N * t₂) ≤ (radius : ℝ)) (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoffRadius scale (path ω))
    let grid := flatParticleGrid (n := n) origin mesh
    let near := shortRangeIndexBlock row radius
    let width := N * t₂
    let ratio := max 1 (2 * R)
    let L := max (peak * (1 + ratio^2)) (4 * tail) * Real.pi * (1 + 1 / width)
    let E := (2 * tail) * width * (2 / (radius : ℝ))
    let C := (truncatedCauchyTimeDerivativeConstant density +
      6 * Real.exp (2 * (density : ℝ) * (Real.pi + 1)) * Real.pi⁻¹) / (Real.pi * (density : ℝ))^2
    (∀ u ∈ Icc (T - 2 * t₂) (T - t₂), ∀ j, U u T row j ≤ peak / (N * (T - u))) →
    (∀ u ∈ Icc (T - 2 * t₂) (T - t₂), ∀ j,
      R * (N * (T - u)) < (Nat.dist row.val j.val : ℝ) →
      U u T row j ≤ tail * (N * (T - u)) / (Nat.dist row.val j.val : ℝ)^2) →
    (∀ j ∈ near, (∫ u in averageStart..averageEnd, (U 0 u j source - mesh *
      truncatedCauchyLebesgueDensity (Real.toNNReal u) density cutoff (grid j - grid source))^2) /
      (averageEnd - averageStart) ≤ avgSq) →
    (∀ u ∈ Icc (T - 2 * t₂) (T - t₂), ∀ j ∈ Finset.univ \ near, |U 0 u j source| ≤ M) →
    |mesh * truncatedCauchyLebesgueDensity (Real.toNNReal T) density cutoff (grid row - grid source)| ≤ M' →
    |U 0 T row source - mesh * truncatedCauchyLebesgueDensity (Real.toNNReal T) density cutoff
      (grid row - grid source)| ≤
      L * Real.sqrt (((averageEnd - averageStart) / t₂) * avgSq) +
      mesh * C * (2 * t₂ + mesh * (radius : ℝ)) / (T - 2 * t₂)^2 + E * (M + M') := by
  intro U grid near width ratio L E C hPeak hTail hAvg hFarValue hRef
  let first := T - 2 * t₂
  let stop := T - t₂
  let D := max (peak * (1 + ratio^2)) (4 * tail)
  let envelope := shortRangeIndexCauchyEnvelope row width D
  let A (u : ℝ) := N * (T - u)
  have hWidth : 0 < width := mul_pos hN h₂
  have hFirst₀ : 0 < first := hStart.trans_le hFirst
  have hStop : first < stop := by unfold first stop; linarith only [h₂]
  have hT₀ : 0 < T := by dsimp only [first] at hFirst₀; linarith only [hFirst₀,h₂]
  have hCutoff₀ : 0 < cutoff := hT₀.trans_le hCutoff
  have hs : (0 : ℝ) ∈ Icc 0 last := ⟨le_rfl,hT₀.le.trans hT⟩
  have hFinal : T ∈ Icc stop last := ⟨sub_le_self _ h₂.le,hT⟩
  have hU : ShortRangeKernelOn (fun t => shortRangeIndexRate left right cutoffRadius scale (position t ω)) 0 last U :=
    shortRangeParticleKernel_spec left right cutoffRadius scale hDistinct (fun t => position t ω) hPosition
  have hSym (t : ℝ) (_ : t ∈ Icc 0 last) := shortRangeIndexRate_comm left right cutoffRadius scale (position t ω)
  have hRate (t : ℝ) (_ : t ∈ Icc 0 last) :=
    shortRangeIndexRate_nonneg left right cutoffRadius hScale (position t ω)
  have hSpan (u : ℝ) (hu : u ∈ Icc first stop) : width ≤ A u ∧ A u ≤ 2 * width := by
    constructor
    · exact mul_le_mul_of_nonneg_left (by dsimp only [stop] at hu; linarith only [hu.2]) hN.le
    · have q := mul_le_mul_of_nonneg_left (show T - u ≤ 2 * t₂ by dsimp only [first] at hu; linarith only [hu.1]) hN.le
      exact q.trans_eq (by unfold width; ring)
  have hE (u : ℝ) (hu : u ∈ Icc first stop) (j : Fin n) (_ : j ∈ near) : U u T row j ≤ envelope j :=
    shortRange_entry_le_indexCauchyEnvelope_on_window row j hWidth (hSpan u hu).1 (hSpan u hu).2
      hR hPeak₀ hTail₀ (hPeak u hu j) (hTail u hu j)
  have hD : 0 ≤ D := by unfold D; positivity
  have hMass : (∑ j ∈ near, envelope j) ≤ L :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ near) (fun j _ _ => by
      unfold envelope shortRangeIndexCauchyEnvelope; positivity)).trans
      (sum_shortRangeIndexCauchyEnvelope_le row hWidth hD)
  have hFar (u : ℝ) (hu : u ∈ Icc first stop) : (∑ j ∈ Finset.univ \ near, U u T row j) ≤ E := by
    have hWin : u ∈ Icc 0 last := ⟨hFirst₀.le.trans hu.1,hu.2.trans (hFinal.1.trans hT)⟩
    have hTO : T ∈ Icc u last := ⟨hu.2.trans hFinal.1,hT⟩
    apply sum_shortRangeIndexBlock_compl_le_of_invSq (fun j => U u T row j) row row hRadius
      (by simp) (by positivity : 0 ≤ (2 * tail) * width) (fun j => hU.nonneg hSym hRate hWin hTO row j)
    intro j hj
    have hdIdx : (radius : ℝ) < (Nat.dist row.val j.val : ℝ) := by exact_mod_cast hj
    have hThresh : R * A u ≤ radius := (mul_le_mul_of_nonneg_left (hSpan u hu).2 hR).trans
      ((by ring : R * (2 * width) = 2 * R * width).trans_le hGuard)
    have hd := hTail u hu j (hThresh.trans_lt hdIdx)
    have q := mul_le_mul_of_nonneg_left (hSpan u hu).2 hTail₀
    refine hd.trans ((div_le_div_of_nonneg_right q (sq_nonneg _)).trans_eq ?_)
    simp only [div_eq_mul_inv]
    ring
  have hInt (j : Fin n) (_ : j ∈ near) : IntervalIntegrable (fun u => (U 0 u j source - mesh *
      truncatedCauchyLebesgueDensity (Real.toNNReal u) density cutoff (grid j - grid source))^2)
      volume averageStart averageEnd := by
    have hA : averageStart ≤ averageEnd := hFirst.trans (hStop.le.trans hEnd)
    have hUC : ContinuousOn (fun u => U 0 u j source) (Icc averageStart averageEnd) :=
      ((continuous_apply j).comp_continuousOn (hU.solution 0 hs source).continuousOn).mono
        (Icc_subset_Icc hStart.le hAverageLast)
    have hQ : ContinuousOn (fun u => truncatedCauchyLebesgueDensity (Real.toNNReal u) density cutoff
        (grid j - grid source)) (Icc averageStart averageEnd) := fun u hu =>
      (hasDerivAt_truncatedCauchyLebesgueDensity (hStart.trans_le hu.1) hDensity hCutoff₀
        (grid j - grid source)).continuousAt.continuousWithinAt
    exact ((hUC.sub (hQ.const_mul mesh)).pow 2).intervalIntegrable_of_Icc hA
  have hGeom (j : Fin n) (hj : j ∈ near) : |grid j - grid row| ≤ mesh * (radius : ℝ) := by
    have hj' := (Finset.mem_filter.mp hj).2
    rw [abs_flatParticleGrid_sub origin mesh hMesh j row,Nat.dist_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj') hMesh
  have h := hU.abs_entry_sub_cutoffDensity_le_of_sq_average_on_window hSym hRate hs hFirst₀ hStop hFirst hEnd
    hFinal row source grid near envelope hDensity (by rwa [sub_zero]) hMesh (by positivity : 0 ≤ mesh * (radius : ℝ))
    hM hM' hE hMass hFar
    (fun j hj => by simpa only [sub_zero] using hInt j hj)
    (fun j hj => by simpa only [sub_zero] using hAvg j hj) hGeom hFarValue (by simpa only [sub_zero] using hRef)
  have hWidthEq : stop - first = t₂ := by unfold stop first; ring
  have hTdiff : T - first = 2 * t₂ := by unfold first; ring
  simpa only [sub_zero,hWidthEq,hTdiff] using h

end LevyProbe
