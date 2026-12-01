module

public import Gaussian.LSYClassicalGridPowers

/-! The original time separation supplies the mixed bulk rank and stability margins. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- The genuine short variance-time horizon fits inside every fixed
fraction of the bulk spacing window. This simultaneously supplies the
classical rank bracket, the half-radius mass margin and the stable pole
small-time bound used by the mixed grid. -/
theorem eventually_lsy_mixed_grid_scale_budgets
    {τ K c D P ω₀ ω₁ : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K) (hc : 0 < c)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hGap : ω₁ < ω₀) :
    ∀ᶠ n : ℕ in atTop, ∀ R t₀ T : ℝ, 0 < R →
      τ*(n : ℝ)^(ω₀-1) ≤ t₀ → t₀ ≤ R^2 → 0 ≤ T →
      T ≤ K*(n : ℝ)^(ω₁-1) →
      Real.sqrt T < R/4 ∧ 2*D*Real.sqrt T < c*(R/2) ∧
      (n : ℝ)^(ω₀/2-1) < c*(R/2) ∧ T*(P/t₀) ≤ 1/4 := by
  let q := min (1/8 : ℝ) (c/(8*(D+1)))
  let ε := ω₀-ω₁
  have hε : 0 < ε := sub_pos.mpr hGap
  have hD₁ : 0 < D+1 := add_pos_of_nonneg_of_pos hD zero_lt_one
  have hq : 0 < q := lt_min (by norm_num) (div_pos hc (by positivity))
  have hRat : Tendsto (fun n : ℕ => (K/τ)*(n : ℝ)^(ω₁-ω₀)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul (K/τ)
    simpa only [show -ε=ω₁-ω₀ by unfold ε; ring,Function.comp_def,mul_zero] using h
  have hSmall := hRat.eventually_lt_const (sq_pos_of_pos hq)
  have hRatP := hRat.mul_const P
  rw [zero_mul] at hRatP
  have hRate := hRatP.eventually_lt_const (by norm_num : (0 : ℝ) < 1/4)
  have hRank := eventually_lsy_classical_grid_lt_bulk_mass (ω₀ := ω₀) hτ hc (by norm_num : 0 < (1/2:ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSmall,hRate,hRank] with n hn hSmall hRate hRank
  intro R t₀ T hR hBase hR₀ hT hShort
  let N := (n : ℝ)
  let σ := (K/τ)*N^(ω₁-ω₀)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hσ : 0 ≤ σ := mul_nonneg (div_nonneg hK hτ.le) (Real.rpow_nonneg hN.le _)
  have ht₀ := (mul_pos hτ (Real.rpow_pos_of_pos hN _)).trans_le hBase
  have hShort' : T ≤ σ*t₀ := by
    refine hShort.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hBase hσ))
    unfold σ
    rw [show (K/τ)*N^(ω₁-ω₀)*(τ*N^(ω₀-1)) =
        K*(N^(ω₁-ω₀)*N^(ω₀-1)) by field_simp [hτ.ne'] <;> ring]
    rw [← Real.rpow_add hN,show ω₁-ω₀+(ω₀-1)=ω₁-1 by ring]
  have hSmall' : σ < q^2 := hSmall
  have hSq : Real.sqrt T < q*R := by
    have hStep : T < (q*R)^2 := calc
      T ≤ σ*t₀ := hShort'
      _ ≤ σ*R^2 := mul_le_mul_of_nonneg_left hR₀ hσ
      _ < q^2*R^2 := mul_lt_mul_of_pos_right hSmall' (sq_pos_of_pos hR)
      _ = _ := by ring
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hq.le hR.le)).mp
      (by rwa [Real.sq_sqrt hT])
  have hRank' : N^(ω₀/2-1) < c*(R/2) := by
    simpa only [show (1/2:ℝ)*R=R/2 by ring] using hRank R t₀ hR hBase hR₀
  have hTime : T*(P/t₀) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right hShort' (div_nonneg hP ht₀.le)).trans ?_
    have hUpper : σ*P < 1/4 := by simpa only [Function.comp_apply,zero_mul] using hRate
    have hEq : σ*t₀*(P/t₀) = σ*P := by field_simp [ht₀.ne']
    exact hEq.trans_le hUpper.le
  refine ⟨hSq.trans_le ?_,?_,hRank',hTime⟩
  · have h := mul_le_mul_of_nonneg_right (min_le_left (1/8 : ℝ) (c/(8*(D+1)))) hR.le
    linarith only [h,hR]
  · have hCoeff : 2*D*q ≤ c/4 := by
      have hBound : q ≤ c/(8*(D+1)) := min_le_right _ _
      have h := (le_div_iff₀ (by positivity : 0 < 8*(D+1))).mp hBound
      have hN := mul_nonneg hq.le hD
      nlinarith only [h,hN,hq.le]
    have hPre : 2*D*Real.sqrt T ≤ (c/4)*R := by
      refine (mul_le_mul_of_nonneg_left hSq.le (by positivity : 0 ≤ 2*D)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCoeff hR.le
    exact hPre.trans_lt (by nlinarith only [mul_pos hc hR])

end LevyProbe
