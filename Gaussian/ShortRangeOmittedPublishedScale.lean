module

public import Gaussian.ShortRangeOmittedForceEstimate
public import Gaussian.ShortRangeOmittedRankWindow

/-! The actual retained mask and the unchanged LSY Lemma 3.8 exponents. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The four deterministic terms control the omitted force on a bulk row of the
actual retained mask, with the cutoff, square-root, and outer smoothing scales from
LSY (3.61). The diagonal does not need a separation hypothesis. -/
theorem abs_shortRangeMaskedOmittedForce_le_published_scale {n : ℕ}
    (J : Fin n → Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) (k : ℕ)
    (hJ : ∀ j, j ∈ J i ↔ i ≠ j ∧ Nat.dist i.val j.val ≤ k)
    (μ : Measure ℝ) (S : Set ℝ) (E' m m₀ : ℝ)
    {ωℓ ωA ω₀ G C R A₃ A₄ q : ℝ}
    (hω : ωℓ ≤ ωA) (hG : 0 < G) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄) :
    let N := (n:ℝ)
    let ℓ := N^ωℓ
    let t₀ := N^ω₀/N
    let r := (Real.sqrt (N*G))⁻¹
    let d := N^ωA/N^ω₀
    let K := (Finset.univ : Finset (Fin n)).filter (fun j =>
      (j.val:ℤ) < (i.val:ℤ)-k ∨ (i.val:ℤ)+k < (j.val:ℤ))
    (k:ℝ) ≤ ℓ → q ≤ N^ωA →
    |N⁻¹*∑ j ∈ K, (v i-v j)⁻¹-(∫ x in S, (v i-x)⁻¹ ∂μ)| ≤
      (5*C^2)*(R/ℓ)+(6*C+1)*(R/Real.sqrt (N*G)) →
    |(∫ x in S, (v i-x)⁻¹ ∂μ)-(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤ (4*C^2)*(R/ℓ) →
    |m₀-m| ≤ A₃*(q/(N*t₀)) →
    |m+(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤ A₄*((k:ℝ)/(N*t₀)) →
    |N⁻¹*∑ j ∈ Finset.univ \ J i, (v i-v j)⁻¹+m₀| ≤
      (9*C^2+6*C+1+A₃+A₄)*R*(d+ℓ⁻¹+r) := by
  intro N ℓ t₀ r d K hk hq h₁ h₂ h₃ h₄
  have hN : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hNp _
  have hr : 0 ≤ r := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hd : 0 ≤ d := div_nonneg (Real.rpow_nonneg hNp.le _) (Real.rpow_nonneg hNp.le _)
  have hCp : 0 ≤ C := zero_le_one.trans hC
  have hRp : 0 ≤ R := zero_le_one.trans hR
  let A₁ := 5*C^2+6*C+1
  let A₂ := 4*C^2
  have hB₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hB₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have h₁' : |N⁻¹*∑ j ∈ K, (v i-v j)⁻¹-(∫ x in S, (v i-x)⁻¹ ∂μ)| ≤ A₁*R*(ℓ⁻¹+r) := by
    refine h₁.trans ?_
    rw [div_eq_mul_inv R (Real.sqrt (N*G))]
    have hCross₁ : 0 ≤ (5*C^2)*R*r := by positivity
    have hCross₂ : 0 ≤ (6*C+1)*R*ℓ⁻¹ := by positivity
    rw [div_eq_mul_inv]
    change (5*C^2)*(R*ℓ⁻¹)+(6*C+1)*(R*r) ≤ _
    dsimp [A₁]
    nlinarith only [hCross₁,hCross₂]
  have h₂' : |(∫ x in S, (v i-x)⁻¹ ∂μ)-(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤ A₂*R*ℓ⁻¹ := by
    simpa only [A₂,div_eq_mul_inv,mul_assoc] using h₂
  have ht : N*t₀ = N^ω₀ := by dsimp [t₀]; field_simp
  have h₃' : |m₀-m| ≤ A₃*d := by
    apply h₃.trans
    rw [ht]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (Real.rpow_nonneg hNp.le _)) hA₃
  have h₄' : |m+(∫ x in S, (E'-x)⁻¹ ∂μ)| ≤ A₄*d :=
    h₄.trans (mul_le_mul_of_nonneg_left (shortRange_cutoff_density_error_le_outer hN hω hk) hA₄)
  rw [sum_shortRangeMask_compl_eq_outside_rank_interval J v i k hJ]
  have h := abs_shortRangeOmittedForce_le_LSY_scale K v μ S N⁻¹ (v i) E' m m₀
    hB₁ hB₂ hA₃ hA₄ hℓ hr hd hR h₁' h₂' h₃' h₄'
  refine h.trans ?_
  dsimp [A₁,A₂]
  ring_nf
  exact le_rfl

end LevyProbe
