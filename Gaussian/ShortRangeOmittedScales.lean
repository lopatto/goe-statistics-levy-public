module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The original smoothing and cutoff scales in LSY Lemma 3.8. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The height `sqrt (G/N)` balances the two far-tail regularization errors. The original
smoothing relation also puts that height above every allowed lower local-law scale with
exponent at most `1/4`. -/
theorem shortRange_balanced_height_scales {N G ω₀ σ δ : ℝ}
    (hN : 1 ≤ N) (hG : 0 < G) (hω₀ : 0 ≤ ω₀) (hσ : 0 ≤ σ) (hδ : δ ≤ 1/4)
    (hSmooth : N^ω₀/N ≤ N^(-σ)*G^2) :
    let η := Real.sqrt (G/N)
    0 < η ∧ η ≤ G ∧ N^δ/N ≤ η ∧
      N*η = Real.sqrt (N*G) ∧ η/G = (Real.sqrt (N*G))⁻¹ ∧
      1/(N*G) ≤ (Real.sqrt (N*G))⁻¹ := by
  intro η
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hBase : 1/N ≤ G^2 := by
    calc
      _ ≤ N^ω₀/N := div_le_div_of_nonneg_right (Real.one_le_rpow hN hω₀) hNp.le
      _ ≤ _ := hSmooth
      _ ≤ 1*G^2 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.2 hσ)) (sq_nonneg G)
      _ = _ := one_mul _
  have hNsq : N ≤ (N*G)^2 := by
    have h1 := (div_le_iff₀ hNp).1 hBase
    have h2 := mul_le_mul_of_nonneg_right h1 hNp.le
    nlinarith only [h2]
  have hGs : Real.sqrt N ≤ N*G := by
    have h := Real.sqrt_le_sqrt hNsq
    rwa [Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg hNp.le hG.le)] at h
  have hNG : 1 ≤ N*G := (by
    have h := Real.sqrt_le_sqrt hN
    rwa [Real.sqrt_one] at h : 1 ≤ Real.sqrt N).trans hGs
  have hη : 0 < η := Real.sqrt_pos.2 (div_pos hG hNp)
  have hηSq : η^2 = G/N := Real.sq_sqrt (div_nonneg hG.le hNp.le)
  have hEtaLe : η ≤ G := by
    have h0 : G/N ≤ G^2 := (div_le_iff₀ hNp).2 (by
      have h := mul_le_mul_of_nonneg_right hNG hG.le
      nlinarith only [h])
    have h := Real.sqrt_le_sqrt h0
    rwa [Real.sqrt_sq hG.le] at h
  have hScale : N*η = Real.sqrt (N*G) := by
    apply (mul_self_inj_of_nonneg (mul_nonneg hNp.le hη.le) (Real.sqrt_nonneg _)).1
    rw [← sq,← sq,mul_pow,hηSq,Real.sq_sqrt (mul_nonneg hNp.le hG.le)]
    field_simp
  have hQuarter : N^(1/4:ℝ) ≤ Real.sqrt (N*G) := by
    have h := Real.sqrt_le_sqrt hGs
    rw [Real.sqrt_eq_rpow (Real.sqrt N),Real.sqrt_eq_rpow N,← Real.rpow_mul hNp.le] at h
    norm_num at h
    exact h
  have hLower : N^δ/N ≤ η := by
    apply (div_le_iff₀ hNp).2
    rw [mul_comm η N,hScale]
    exact (Real.rpow_le_rpow_of_exponent_le hN hδ).trans hQuarter
  have hBalance : η/G = (Real.sqrt (N*G))⁻¹ := by
    rw [← hScale,← one_div]
    apply (div_eq_div_iff hG.ne' (mul_pos hNp hη).ne').2
    have hE := (eq_div_iff hNp.ne').1 hηSq
    nlinarith only [hE]
  have hR : 1 ≤ Real.sqrt (N*G) := by
    have h := Real.sqrt_le_sqrt hNG
    rwa [Real.sqrt_one] at h
  have hR' : Real.sqrt (N*G) ≤ N*G := by
    have h := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg (N*G))
    rw [one_mul,← sq,Real.sq_sqrt (mul_nonneg hNp.le hG.le)] at h
    exact h
  refine ⟨hη,hEtaLe,hLower,hScale,hBalance,?_⟩
  rw [one_div]
  exact inv_anti₀ (zero_lt_one.trans_le hR) hR'

/-- The cardinal cutoff can be rounded down without changing its lower scale by more
than a factor of two. -/
theorem half_le_natFloor_of_two_le {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ (⌊x⌋₊:ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith only [h,hx]

/-- The span of the inner labels is smaller than the outer comparison window at the
original powers of `N`. -/
theorem shortRange_cutoff_power_le_outer {N ωℓ ωA : ℝ}
    (hN : 1 ≤ N) (h : ωℓ ≤ ωA) : N^ωℓ ≤ N^ωA :=
  Real.rpow_le_rpow_of_exponent_le hN h

end LevyProbe
