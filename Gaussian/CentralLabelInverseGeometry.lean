module

public import Gaussian.ClassicalQuantileInverse
import Mathlib.Topology.Order.ProjIcc

/-! The exact inverse of the continuous interpolation on its physical interior. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Keep the central label map fixed beyond its two endpoint labels. -/
def clampedCentralLabel (lo hi : ℝ) (h : lo ≤ hi) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ψ (projIcc lo hi h x : ℝ)

theorem clampedCentralLabel_eq_of_mem {lo hi : ℝ} (h : lo ≤ hi) (ψ : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Icc lo hi) :
    clampedCentralLabel lo hi h ψ x = ψ x := by
  rw [clampedCentralLabel,projIcc_of_mem _ hx]

theorem continuous_clampedCentralLabel {lo hi : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) : Continuous (clampedCentralLabel lo hi h ψ) := by
  exact hC.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun x => (projIcc lo hi h x).property)

theorem monotone_clampedCentralLabel {lo hi : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hM : MonotoneOn ψ (Icc lo hi)) : Monotone (clampedCentralLabel lo hi h ψ) := by
  intro x y hxy
  exact hM (projIcc lo hi h x).property (projIcc lo hi h y).property
    (monotone_projIcc h hxy)

theorem hasDerivAt_clampedCentralLabel {lo hi x q : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hx : x ∈ Ioo lo hi) (hD : HasDerivAt ψ q x) :
    HasDerivAt (clampedCentralLabel lo hi h ψ) q x :=
  hD.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
    (fun _ hy => clampedCentralLabel_eq_of_mem h ψ (Ioo_subset_Icc_self hy)))

/-- Threshold inversion of the clamped map recovers its unique interior
label at every energy strictly between its physical endpoints. -/
theorem inverseCentralLabel_mem_and_eq {lo hi : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi)) {E : ℝ}
    (hE : E ∈ Ioo (ψ lo) (ψ hi)) :
    let q := classicalSpectralLocation (clampedCentralLabel lo hi h ψ) E
    q ∈ Ioo lo hi ∧ ψ q = E := by
  intro q
  obtain ⟨x,hx,hxE⟩ := intermediate_value_Icc h hC ⟨hE.1.le,hE.2.le⟩
  have hx' : x ∈ Ioo lo hi := by
    constructor
    · apply lt_of_le_of_ne hx.1
      intro he
      exact hE.1.ne (he ▸ hxE)
    · apply lt_of_le_of_ne hx.2
      intro he
      exact hE.2.ne ((he ▸ hxE).symm)
  have hEq : clampedCentralLabel lo hi h ψ x = E := (clampedCentralLabel_eq_of_mem h ψ hx).trans hxE
  have hStrict : StrictMonoOn (clampedCentralLabel lo hi h ψ) (Ioo lo hi) := by
    intro a ha b hb hab
    rw [clampedCentralLabel_eq_of_mem h ψ (Ioo_subset_Icc_self ha),
      clampedCentralLabel_eq_of_mem h ψ (Ioo_subset_Icc_self hb)]
    exact hS (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab
  have hInv := classicalSpectralLocation_cdf_of_strictMonoOn
    (monotone_clampedCentralLabel h hS.monotoneOn) hStrict hx'
  rw [hEq] at hInv
  change q = x at hInv
  rw [hInv]
  exact ⟨hx',hxE⟩

theorem monotoneOn_inverseCentralLabel {lo hi : ℝ} (h : lo ≤ hi) {ψ : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi)) :
    MonotoneOn (classicalSpectralLocation (clampedCentralLabel lo hi h ψ)) (Ioo (ψ lo) (ψ hi)) := by
  intro a ha b hb hab
  have ha' := inverseCentralLabel_mem_and_eq h hC hS ha
  have hb' := inverseCentralLabel_mem_and_eq h hC hS hb
  exact (hS.le_iff_le (Ioo_subset_Icc_self ha'.1) (Ioo_subset_Icc_self hb'.1)).mp
    (ha'.2.trans_le (hab.trans_eq hb'.2.symm))

theorem hasDerivAt_inverseCentralLabel {lo hi : ℝ} (h : lo ≤ hi) {ψ d : ℝ → ℝ}
    (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi)) {E : ℝ}
    (hE : E ∈ Ioo (ψ lo) (ψ hi))
    (hD : ∀ x ∈ Ioo lo hi, HasDerivAt ψ (d x) x)
    (hPos : ∀ x ∈ Ioo lo hi, 0 < d x) :
    let q := classicalSpectralLocation (clampedCentralLabel lo hi h ψ)
    HasDerivAt q (d (q E))⁻¹ E := by
  intro q
  have hInv := inverseCentralLabel_mem_and_eq h hC hS hE
  have hEq : clampedCentralLabel lo hi h ψ (q E) = E :=
    (clampedCentralLabel_eq_of_mem h ψ (Ioo_subset_Icc_self hInv.1)).trans hInv.2
  have hStrict : StrictMonoOn (clampedCentralLabel lo hi h ψ) (Ioo lo hi) := by
    intro a ha b hb hab
    rw [clampedCentralLabel_eq_of_mem h ψ (Ioo_subset_Icc_self ha),
      clampedCentralLabel_eq_of_mem h ψ (Ioo_subset_Icc_self hb)]
    exact hS (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab
  have hD' := hasDerivAt_classicalSpectralLocation_cdf (continuous_clampedCentralLabel h hC)
    (monotone_clampedCentralLabel h hS.monotoneOn) hStrict hInv.1
    (hPos _ hInv.1).ne' (hasDerivAt_clampedCentralLabel h hInv.1 (hD _ hInv.1))
  rwa [hEq] at hD'

/-- The inverse image in the weighted change of variables is exact on
any subwindow of the atom-free physical interior. -/
theorem image_inverseCentralLabel_eq_preimage {lo hi : ℝ} (h : lo ≤ hi)
    {ψ transport : ℝ → ℝ} (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi))
    (hSame : EqOn transport ψ (Icc lo hi)) {J : Set ℝ} (hJ : J ⊆ Ioo (ψ lo) (ψ hi)) :
    (classicalSpectralLocation (clampedCentralLabel lo hi h ψ)) '' J =
      transport ⁻¹' J ∩ Ico lo hi := by
  let q := classicalSpectralLocation (clampedCentralLabel lo hi h ψ)
  ext x
  constructor
  · rintro ⟨E,hE,rfl⟩
    have hh := inverseCentralLabel_mem_and_eq h hC hS (hJ hE)
    refine ⟨?_,hh.1.1.le,hh.1.2⟩
    show transport (q E) ∈ J
    rw [hSame (Ioo_subset_Icc_self hh.1),hh.2]
    exact hE
  · intro hx
    have hx' : x ∈ Icc lo hi := ⟨hx.2.1,hx.2.2.le⟩
    have hE : transport x ∈ J := hx.1
    have hInv := inverseCentralLabel_mem_and_eq h hC hS (hJ hE)
    refine ⟨transport x,hE,?_⟩
    apply hS.injOn (Ioo_subset_Icc_self hInv.1) hx'
    exact hInv.2.trans (hSame hx')

end LevyProbe
