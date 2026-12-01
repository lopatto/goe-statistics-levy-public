module

public import Gaussian.LSYInterpolationInitialSeparation
public import Gaussian.NativeGaussianSlope

/-! The original post-smoothing time stays in the native local-law domain. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Every elapsed time through one more smoothing window has the same
native stability hypotheses, and the balanced comparison height lies
between the microscopic grid floor and any fixed positive cap. -/
theorem eventually_lsy_nativeEndpoint_trace_scale
    {δ κ H : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hκ' : 4*κ ≤ δ) (hH : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ T : ℝ,
      0 < G → G ≤ 1 → (n : ℝ)^(δ-1) ≤ g → (n : ℝ)^δ*g ≤ t₀ →
      t₀ ≤ (n : ℝ)^(-δ)*G^2 → T ≤ t₀ →
      let N := (n : ℝ)
      let η := Real.sqrt (t₀/N)
      0 < t₀ ∧ N^(κ-1) ≤ g ∧ N^(2*κ)*g < G ∧
      η ∈ Icc (N^(4*κ-1)) H ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        N^κ*g ≤ t₀+t ∧ t₀+t ≤ N^(-κ)*G^2 := by
  have hκδ : κ ≤ δ := by linarith only [hκ,hκ']
  have hGap : 0 < δ-κ := by linarith only [hκ,hκ']
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop hGap).comp hCast).eventually_ge_atTop (2 : ℝ)
  have hSmall := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2 : ℝ))).comp hCast).eventually_le_const hH
  filter_upwards [eventually_ge_atTop (2 : ℕ),hGrow,hSmall] with n hn hGrow hSmall
  intro G g t₀ T hG hG₁ hg ht₀ ht₁ hT N η
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := by linarith only [hN₂]
  have hN₁ : 1 ≤ N := by linarith only [hN₂]
  have hN' : 1 < N := by linarith only [hN₂]
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have ht : 0 < t₀ := (mul_pos (Real.rpow_pos_of_pos hN δ) hg₀).trans_le ht₀
  have hLow (α : ℝ) (hα : α ≤ δ) : N^α*g ≤ t₀ :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ hα) hg₀.le).trans ht₀
  have hGapG : t₀ < G := by
    have hD : N^(-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN' (neg_neg_of_pos hδ)
    have hSq : G^2 ≤ G := by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hG₁)]
    exact (ht₁.trans_lt ((mul_lt_mul_of_pos_right hD (sq_pos_of_pos hG)).trans_eq (one_mul _))).trans_le hSq
  have hT₁ : t₀ ≤ 1 := hGapG.le.trans hG₁
  have hηH : η ≤ H := by
    have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hT₁ hN.le)
    refine h.trans ?_
    have he : Real.sqrt (1/N) = N^(-(1/2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg_one N,← Real.rpow_mul hN.le]
      congr 1
      ring
    rw [he]
    exact hSmall
  have hηLow : N^(δ-1) ≤ η := by
    apply (sq_le_sq₀ (Real.rpow_nonneg hN.le _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity),← Real.rpow_natCast,← Real.rpow_mul hN.le]
    have hLarge := (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN.le δ)).trans ht₀
    have hEq : N^((δ-1)*((2:ℕ):ℝ)) = (N^δ*N^(δ-1))/N := by
      rw [← Real.rpow_add hN,show N^((δ-1)*((2:ℕ):ℝ)) = N^(δ+(δ-1)-1) by congr 1; push_cast; ring,
        Real.rpow_sub hN,Real.rpow_one]
    rw [hEq]
    exact div_le_div_of_nonneg_right hLarge hN.le
  refine ⟨ht,(Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hκδ 1)).trans hg,
    (hLow _ (by linarith only [hκ,hκ'])).trans_lt hGapG,
    ⟨(Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hκ' 1)).trans hηLow,hηH⟩,?_⟩
  intro t htT
  refine ⟨(hLow κ hκδ).trans (le_add_of_nonneg_right htT.1),?_⟩
  have hExp : 2*N^(-δ) ≤ N^(-κ) := by
    have hG : 2 ≤ N^(δ-κ) := hGrow
    have h := mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hN.le (-δ))
    rw [← Real.rpow_add hN,show -δ+(δ-κ)=-κ by ring,mul_comm] at h
    exact h
  have hS := ht₁.trans' (htT.2.trans hT)
  exact (add_le_add ht₁ hS).trans ((show N^(-δ)*G^2+N^(-δ)*G^2 = (2*N^(-δ))*G^2 by ring).le.trans
    (mul_le_mul_of_nonneg_right hExp (sq_nonneg _)))

end LevyProbe
