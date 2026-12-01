module

public import Gaussian.CanonicalMixedInnerAnchorData
public import Gaussian.ShortRangeReciprocalPathDerivative
public import Mathlib.Data.Nat.Dist

/-! Exact native classical masses and spacings on the selected wide interval. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The true cumulative masses and the common bulk bounds give absolute
rank spacings for the actual compact paths on their unclamped interval. -/
theorem shortRange_nativeClassicalGeometry
    {n : ℕ} {il iu : Fin n}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {E rho T t₀ c D b V P ρ₀ C Cgap p : ℝ}
    (hR : 0 < rho) (hc : 0 < c) (hD : 0 < D)
    (hC : 1/c ≤ C) (hGap : D ≤ Cgap)
    (hBulk : CanonicalMixedBulkWindow μ E rho T t₀ c D b V P ρ₀)
    (Γ : DysonWindowPath n T) (initial : Fin n → ℝ)
    (t : Icc (0:ℝ) T) :
    let N := (n:ℝ)
    let ν := freeSpectralMeasureLaw μ t.val
    let rank (i : Fin n) := ((i.val:ℝ)+p)/N
    (∀ i ∈ Icc il iu, CanonicalMixedInnerAnchorData μ E rho T (rank i) (initial i)) →
    (∀ i ∈ Icc il iu, Γ t i = classicalSpectralLocation (fun e => ν.real (Iic e)) (rank i)) →
    (∀ i ∈ Icc il iu, Γ t i ∈ Icc (E-rho) (E+rho) ∧ ν.real (Iic (Γ t i)) = rank i) ∧
    (∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
      |Γ t i-Γ t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
      (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ t i-Γ t j|) := by
  intro N ν rank hAnchors hEq
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt il.isLt)
  have hPosition (i : Fin n) (hi : i ∈ Icc il iu) :
      Γ t i ∈ Icc (E-rho) (E+rho) ∧ ν.real (Iic (Γ t i)) = rank i := by
    rw [hEq i hi]
    exact (hAnchors i hi).rankIdentity t.val t.property
  refine ⟨hPosition,?_⟩
  have hOrdered (i : Fin n) (hi : i ∈ Icc il iu) (j : Fin n) (hj : j ∈ Icc il iu) (hij : i ≤ j) :
      |Γ t i-Γ t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
      (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ t i-Γ t j| := by
    let d := (Nat.dist i.val j.val:ℝ)
    have hd : 0 ≤ d := by positivity
    have hRank : rank j-rank i = d/N := by
      change ((j.val:ℝ)+p)/N-((i.val:ℝ)+p)/N = d/N
      have hij' : i.val ≤ j.val := hij
      dsimp only [d]
      rw [Nat.dist_eq_sub_of_le hij',Nat.cast_sub hij']
      ring
    have hRankLe : rank i ≤ rank j := sub_nonneg.mp
      (hRank ▸ (div_nonneg hd hN.le : 0 ≤ d/N))
    have hiPos := hPosition i hi
    have hjPos := hPosition j hj
    have hSpan := canonicalMixedBulkWindow_signed_classical_spacing μ hR hc hD hBulk t.property
      hiPos.1 hjPos.1 hiPos.2 hjPos.2 hRankLe
    rw [hRank] at hSpan
    have hΔ : 0 ≤ Γ t j-Γ t i := (div_nonneg (div_nonneg hd hN.le) hD.le).trans hSpan.1
    rw [abs_sub_comm (Γ t i),abs_of_nonneg hΔ]
    constructor
    · calc
        _ ≤ d/N/c := hSpan.2
        _ = ((1/c)/N)*d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hN.le) hd
    · have hLower := hSpan.1
      rw [div_div] at hLower
      have hDscaled := (div_le_iff₀ (mul_pos hN hD)).mp hLower
      rw [mul_comm (Γ t j-Γ t i) (N*D)] at hDscaled
      exact hDscaled.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGap hN.le) hΔ)
  intro i hi j hj
  rcases le_total i j with hij | hji
  · exact hOrdered i hi j hj hij
  · simpa only [abs_sub_comm (Γ t j),Nat.dist_comm j.val i.val] using hOrdered j hj i hi hji

end LevyProbe
