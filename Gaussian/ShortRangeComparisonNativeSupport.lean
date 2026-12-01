module

public import Gaussian.ShortRangeComparisonCenteredGridMargin
public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.ShortRangeComparisonNativeRankWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Actual amplitude and the rank support of the physical comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Set MeasureTheory
open scoped NNReal

namespace LevyProbe

/-- Keeping the compact collision-free and Brownian identity on a
chosen good event does not spend any additional probability. -/
theorem exists_measurable_subset_with_ae_predicate
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (good : Set Ω) (hGood : MeasurableSet good)
    {predicate : Ω → Prop} (h : ∀ᵐ ω ∂Q, predicate ω) :
    ∃ A : Set Ω, MeasurableSet A ∧ A ⊆ good ∧ Q Aᶜ ≤ Q goodᶜ ∧ ∀ ω ∈ A, predicate ω := by
  obtain ⟨null,hSub,hNullM,hNull⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  let A := good\null
  refine ⟨A,hGood.diff hNullM,sdiff_subset,?_,?_⟩
  · calc
      Q Aᶜ = Q (goodᶜ ∪ null) := congr rfl (by ext ω; simp [A]; tauto)
      _ ≤ Q goodᶜ+Q null := measure_union_le _ _
      _ = _ := by rw [hNull,add_zero]
  · intro ω hω
    exact not_not.mp (fun hn => hω.2 (hSub hn))

/-- The true normalized cutoff amplitude inherits the (1/t) peak
from the actual source column at that same time. -/
theorem shortRangeComparison_native_weight_le
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right ell : ℕ) (a : Fin n)
    (origin mesh : ℝ) (ρ cutoff : ℝ≥0) (s₀ s : ℝ) {t peak : ℝ}
    (ht : t ∈ Ioc (0:ℝ) last) (ω : Ω) (i : Fin n) :
    let N := (n:ℝ)
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell N⁻¹ (path ω))
    let p := shortRangeKernelCauchyComparisonPaths path position r left right ell N⁻¹ N a origin mesh ρ cutoff s₀ s
    U 0 t i a ≤ peak/(N*t) → p.weight t ω i ≤ peak/t := by
  intro N U p hPeak
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
  change N*shortRangeMeasurableParticleKernel left right ell N⁻¹ i a (path ω,(0,t)) ≤ _
  rw [shortRangeMeasurableParticleKernel_apply left right ell (inv_nonneg.mpr hN.le) (path ω)
    ⟨le_rfl,ht.1.le,ht.2⟩]
  change N*U 0 t i a ≤ _
  refine (mul_le_mul_of_nonneg_left hPeak hN.le).trans_eq ?_
  field_simp [hN.ne',ht.1.ne']

/-- A row within a fifth of the cutoff of an eligible source has
its complete half-cutoff energy block inside the flat core. -/
theorem shortRangeComparison_native_observer_block
    {n ell sourceWidth core : ℕ} (center source observer : Fin n)
    (hSrc : Nat.dist source.val center.val ≤ sourceWidth)
    (hObs : Nat.dist observer.val source.val ≤ ell/5)
    (hFit : sourceWidth+ell/5+ell/2 ≤ core) :
    Nat.dist observer.val center.val ≤ sourceWidth+ell/5 ∧
    ∀ j ∈ shortRangeIndexBlock observer (ell/2), Nat.dist j.val center.val ≤ core := by
  have hNear := (Nat.dist.triangle_inequality observer.val source.val center.val).trans (add_le_add hObs hSrc)
  rw [add_comm] at hNear
  refine ⟨hNear,?_⟩
  intro j hj
  have hj' : Nat.dist j.val observer.val ≤ ell/2 := by
    rw [Nat.dist_comm]
    simpa only [shortRangeIndexBlock,Finset.mem_filter,Finset.mem_univ,true_and] using hj
  exact ((Nat.dist.triangle_inequality j.val observer.val center.val).trans (add_le_add hj' hNear)).trans
    (by rw [add_comm]; exact hFit)

/-- The discarded block's source labels have a uniform physical
margin from the ends of the finite flat grid. -/
theorem shortRangeComparison_native_source_edge_margin
    {n ell sourceWidth core : ℕ} (hn : 16 ≤ n) (center source : Fin n)
    (hCenter : center.val = (n-1)/2) (hSrc : Nat.dist source.val center.val ≤ sourceWidth)
    (hFit : sourceWidth+ell/8 ≤ core) (hCore : core ≤ n/8)
    (origin : ℝ) {mesh ρhi : ℝ} (hρhi : 0 < ρhi) (hMesh : ρhi⁻¹/(n:ℝ) ≤ mesh) :
    let R := 1/(64*ρhi)
    ∀ j ∈ shortRangeIndexBlock source (ell/8),
      R < flatParticleGrid origin mesh j-origin ∧
      R < origin+(n:ℝ)*mesh-flatParticleGrid origin mesh j := by
  intro R j hj
  have hj' : Nat.dist j.val source.val ≤ ell/8 := by
    rw [Nat.dist_comm]
    simpa only [shortRangeIndexBlock,Finset.mem_filter,Finset.mem_univ,true_and] using hj
  have hNear : Nat.dist j.val center.val ≤ n/8 :=
    ((Nat.dist.triangle_inequality j.val source.val center.val).trans (add_le_add hj' hSrc)).trans
      (by rw [add_comm]; exact hFit.trans hCore)
  have hMesh' : (ρhi*(n:ℝ))⁻¹ ≤ mesh := by rw [mul_inv,← div_eq_mul_inv]; exact hMesh
  exact shortRange_centered_flat_grid_position_margin hn center j hCenter hNear origin _ hρhi hMesh'
    (by positivity : (0:ℝ) ≤ 1/(64*ρhi)) (by rw [sub_self,abs_zero])

end LevyProbe
