module

public import Gaussian.LSYCenteredInterpolationCutoff
public import Gaussian.InterpolationScaleBudgets

/-! The original time scales give every fixed fractional initial energy margin. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The initial smoothing stays below any fixed fraction of the bulk,
and microscopic matching is smaller than the same fraction. -/
theorem eventually_lsy_interpolation_initial_separation
    {δ β L a : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2) (hL : 0 ≤ L) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ : ℝ,
      0 < G → G ≤ 1 → (n : ℝ)^(δ-1) ≤ g → (n : ℝ)^δ*g ≤ t₀ →
      t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      let N := (n : ℝ)
      0 < g ∧ g ≤ G ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ t₀ ≤ a*G ∧
        3*Real.sqrt t₀ ≤ a*G ∧ N^(β-1)+L/N ≤ a*G := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTime := (tendsto_rpow_neg_atTop hδ).comp hCast
  have hRoot := ((tendsto_rpow_neg_atTop (half_pos hδ)).const_mul 3).comp hCast
  have hMatch := ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)).const_mul (1+L)).comp hCast
  simp only [mul_zero] at hRoot hMatch
  filter_upwards [eventually_ge_atTop (1 : ℕ),hTime.eventually_le_const ha,hRoot.eventually_le_const ha,
    hMatch.eventually_le_const ha] with n hn hTime hRoot hMatch
  intro G g t₀ hG hG₁ hg ht₀ ht₁ N
  have hn₀ : 0 < n := hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have ht : 0 < t₀ := (mul_pos (Real.rpow_pos_of_pos hN _) hg₀).trans_le ht₀
  have hNG := inv_dimension_le_lsy_bulk_sq hn₀ hδ.le hg ht₀ ht₁
  have hNm : N^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le)
  have hNp : 1 ≤ N^δ := Real.one_le_rpow hN₁ hδ.le
  have hGsq : G^2 ≤ G := by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hG₁)]
  have htG : t₀ ≤ G := (ht₁.trans (mul_le_of_le_one_left (sq_nonneg _) hNm)).trans hGsq
  have hgG : g ≤ G := ((le_mul_of_one_le_left hg₀.le hNp).trans ht₀).trans htG
  have hSmall : t₀ ≤ a*G := ht₁.trans ((mul_le_mul hTime hGsq (sq_nonneg _) ha.le))
  have hSQ : Real.sqrt t₀ ≤ N^(-(δ/2))*G := by
    refine (Real.sqrt_le_sqrt ht₁).trans_eq ?_
    rw [Real.sqrt_mul (Real.rpow_nonneg hN.le _),Real.sqrt_sq hG.le,Real.sqrt_eq_rpow,
      ← Real.rpow_mul hN.le]
    congr 2
    ring
  have hRootG : 3*Real.sqrt t₀ ≤ a*G := by
    have hR : 3*N^(-(δ/2)) ≤ a := hRoot
    exact ((mul_le_mul_of_nonneg_left hSQ (by norm_num)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hR hG.le)
  have hInv : N⁻¹ ≤ N^(β-1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hβ])
  have hHalf : N^(-(1/2 : ℝ)) ≤ G := by
    apply (sq_le_sq₀ (Real.rpow_nonneg hN.le _) hG.le).1
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]
    rw [show -(1/2 : ℝ)*((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num,Real.rpow_neg_one]
    exact hNG
  have hPow : N^(β-1) = N^(β-1/2)*N^(-(1/2 : ℝ)) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hM : (1+L)*N^(β-1/2) ≤ a := by simpa only [Function.comp_def,neg_sub] using hMatch
  have hLR : L/N ≤ L*N^(β-1) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hInv hL
  have hEnd : N^(β-1)+L/N ≤ a*G := calc
    _ ≤ (1+L)*N^(β-1) := (add_le_add le_rfl hLR).trans_eq (by ring)
    _ = ((1+L)*N^(β-1/2))*N^(-(1/2 : ℝ)) := by rw [hPow,mul_assoc]
    _ ≤ a*G := mul_le_mul hM hHalf (Real.rpow_nonneg hN.le _) ha.le
  exact ⟨hg₀,hgG,ht,htG.trans hG₁,hSmall,hRootG,hEnd⟩

end LevyProbe
