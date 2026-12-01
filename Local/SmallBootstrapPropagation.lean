module

public import Local.SmallBootstrapMoments
public import Local.BulkGridGeometry

/-! The near-zero weighted stability and moment conditions propagate down each grid column. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- The three conditions required to apply the source near-zero point estimate. -/
def SmallBootstrapAdmissible {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (P : Measure (UpperEntries n)) (j : Fin n) (E η : ℝ) (hη : 0 < η)
    (Ω : AngularProfilePair) (ε radius : ℝ) : Prop :=
  ‖smallAngularMean hβ hβ₁ hs P j E η hη-Ω‖ ≤ radius ∧
    ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^β ∂P) ∧
    smallDiagonalSecondMoment P j E η ≤ ε⁻¹

private theorem smallBootstrap_next_point {β s ε radius : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 < s) {n : ℕ} (P : Measure (UpperEntries n)) [IsFiniteMeasure P]
    (j : Fin n) (E η η' : ℝ) (hη : 0 < η) (hη' : 0 < η') (Ω₀ Ω Ω' : AngularProfilePair)
    (hΩ : ‖Ω-Ω₀‖ ≤ radius/8) (hΩ' : ‖Ω'-Ω₀‖ ≤ radius/8)
    (hPos : 2*Real.Gamma (1-β)*ε ≤ smallAngularMidpoint Ω)
    (hGood : ‖smallAngularMean hβ hβ₁ hs P j E η hη-Ω‖ ≤
      min (radius/4) (Real.Gamma (1-β)*ε/2))
    (hJ : smallDiagonalSecondMoment P j E η ≤ ε⁻¹/2)
    (hMove : ‖smallAngularMean hβ hβ₁ hs P j E η' hη'-smallAngularMean hβ hβ₁ hs P j E η hη‖ ≤
      min (radius/4) (Real.Gamma (1-β)*ε/2))
    (hJmove : |smallDiagonalSecondMoment P j E η'-smallDiagonalSecondMoment P j E η| ≤ ε⁻¹/2) :
    SmallBootstrapAdmissible hβ hβ₁ hs P j E η' hη' Ω' ε radius := by
  let γ := smallAngularMean hβ hβ₁ hs P j E η hη
  let γ' := smallAngularMean hβ hβ₁ hs P j E η' hη'
  have hγ := hGood.trans (min_le_left _ _)
  have hγ' := hMove.trans (min_le_left _ _)
  have hNear : ‖γ'-Ω‖ ≤ Real.Gamma (1-β)*ε := by
    have h := norm_add_le (γ'-γ) (γ-Ω)
    rw [sub_add_sub_cancel] at h
    linarith only [h,hGood.trans (min_le_right _ _),hMove.trans (min_le_right _ _)]
  have hMom := smallBootstrap_moments_of_near hβ hβ₁ hs P j E η' hη' Ω
    (smallDiagonalSecondMoment P j E η) _ _ hPos hJ hNear hJmove le_rfl le_rfl
  exact ⟨smallBootstrap_stability_of_near hΩ hΩ' hγ hγ',hMom⟩

/-- `localsmallalpha`: once the fixed-height initialization and the recovered
point bounds are supplied, the manuscript grid verifies the three admissibility
conditions throughout a column and for every off-grid height in it. -/
theorem smallBootstrap_admissible_of_seed {β s ε radius low H E : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) {n L : ℕ} (hn : 0 < n)
    (hL : 0 < L) (hHL : H-low ≤ L) (hlow : 0 < low) (hH : low ≤ H)
    (P : Measure (UpperEntries n)) [IsFiniteMeasure P] (j : Fin n)
    (Ω₀ : AngularProfilePair) (Ω : ℝ → AngularProfilePair)
    (hΩ : ∀ η ∈ Icc low H, ‖Ω η-Ω₀‖ ≤ radius/8 ∧ 2*Real.Gamma (1-β)*ε ≤ smallAngularMidpoint (Ω η))
    (hSeed : SmallBootstrapAdmissible hβ hβ₁ hs P j E H (hlow.trans_le hH) (Ω H) ε radius)
    (hRecover : ∀ η (hη : η ∈ Icc low H),
      SmallBootstrapAdmissible hβ hβ₁ hs P j E η (hlow.trans_le hη.1) (Ω η) ε radius →
      ‖smallAngularMean hβ hβ₁ hs P j E η (hlow.trans_le hη.1)-Ω η‖ ≤
        min (radius/4) (Real.Gamma (1-β)*ε/2) ∧
      smallDiagonalSecondMoment P j E η ≤ ε⁻¹/2)
    (hMove : ∀ η η' (hη : η ∈ Icc low H) (hη' : η' ∈ Icc low H), |η'-η| ≤ (n:ℝ)^(-5:ℝ) →
      ‖smallAngularMean hβ hβ₁ hs P j E η' (hlow.trans_le hη'.1)-
        smallAngularMean hβ hβ₁ hs P j E η (hlow.trans_le hη.1)‖ ≤
        min (radius/4) (Real.Gamma (1-β)*ε/2) ∧
      |smallDiagonalSecondMoment P j E η'-smallDiagonalSecondMoment P j E η| ≤ ε⁻¹/2) :
    ∀ η (hη : η ∈ Icc low H),
      SmallBootstrapAdmissible hβ hβ₁ hs P j E η (hlow.trans_le hη.1) (Ω η) ε radius := by
  let M := L*n^5
  let height := bulkMeshHeight low H M
  have hM : 0 < M := Nat.mul_pos hL (pow_pos hn _)
  have hHeight (k : ℕ) (hk : k ≤ M) : height k ∈ Icc low H := bulkMeshHeight_mem_Icc hH hM hk
  have hStep := bulk_mesh_step_le hL hn hHL
  have hTransfer {η η' : ℝ} (hη : η ∈ Icc low H) (hη' : η' ∈ Icc low H)
      (hDist : |η'-η| ≤ (n:ℝ)^(-5:ℝ))
      (hA : SmallBootstrapAdmissible hβ hβ₁ hs P j E η (hlow.trans_le hη.1) (Ω η) ε radius) :
      SmallBootstrapAdmissible hβ hβ₁ hs P j E η' (hlow.trans_le hη'.1) (Ω η') ε radius := by
    obtain ⟨hγ,hJ⟩ := hRecover η hη hA
    obtain ⟨hvγ,hvJ⟩ := hMove η η' hη hη' hDist
    exact smallBootstrap_next_point hβ hβ₁ hs P j E η η' _ _ Ω₀ (Ω η) (Ω η')
      (hΩ η hη).1 (hΩ η' hη').1 (hΩ η hη).2 hγ hJ hvγ hvJ
  have hGrid (k : ℕ) (hk : k ≤ M) :
      SmallBootstrapAdmissible hβ hβ₁ hs P j E (height k) (hlow.trans_le (hHeight k hk).1)
        (Ω (height k)) ε radius := by
    induction k with
    | zero => simpa only [height,bulkMeshHeight_zero] using hSeed
    | succ k ih =>
      have hOld : k ≤ M := Nat.le_of_succ_le hk
      refine hTransfer (hHeight k hOld) (hHeight (k+1) hk) ?_ (ih hOld)
      change |bulkMeshHeight low H M (k+1)-bulkMeshHeight low H M k| ≤ _
      rw [bulkMeshHeight_succ,sub_sub_cancel_left,abs_neg,abs_of_nonneg]
      · exact hStep
      · exact div_nonneg (sub_nonneg.mpr hH) (Nat.cast_nonneg _)
  intro η hη
  obtain ⟨k,hk,hNear⟩ := exists_bulkMeshHeight_dist_le hM hη
  exact hTransfer (hHeight k hk) hη (hNear.trans hStep) (hGrid k hk)

end LevyProbe
