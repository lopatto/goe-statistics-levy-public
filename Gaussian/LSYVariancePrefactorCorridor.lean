module

public import Gaussian.ShortVarianceSplit

/-! A bounded auxiliary variance prefactor preserves the original bulk corridor. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- The original variance window leaves the whole fixed-multiple short
interval available for choosing the deterministic smoothing time. -/
theorem eventually_lsy_variance_prefactor_corridor {δ ω₁ K : ℝ}
    (hδ : 0 < δ) (hω₁ : 0 < ω₁) (hGap : ω₁ < 2*δ) (hK : 0 ≤ K) :
    let d := δ/4
    ∀ᶠ n : ℕ in atTop, ∀ g G t : ℝ,
      0 < G → G ≤ 1 → (n:ℝ)^(δ-1) ≤ g → (n:ℝ)^δ*g ≤ t → t ≤ (n:ℝ)^(-δ)*G^2 →
      let N := (n:ℝ)
      let a := t-K*N^(ω₁-1)
      a ≤ t ∧ N⁻¹ ≤ G^2 ∧ N^(d-1) ≤ g ∧ N^(2*d)*g < G ∧ t ≤ N^(-d)*G ∧
      ∀ s ∈ Icc a t, 0 < s ∧ t/2 ≤ s ∧
        N^(δ/2)*g ≤ s ∧ s ≤ N^(-δ/2)*G^2 ∧ (1/2:ℝ)*N^(2*δ-1) ≤ s := by
  intro d
  let ω := (ω₁+2*δ)/2
  have hω : ω₁ < ω := by unfold ω; linarith only [hGap]
  have hω₀ : 0 < ω := hω₁.trans hω
  have hωδ : ω < 2*δ := by unfold ω; linarith only [hGap]
  have hd : 0 < d := by unfold d; positivity
  have hdδ : d < δ := by unfold d; linarith only [hδ]
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := ((tendsto_rpow_atTop (sub_pos.mpr hω)).comp hCast).eventually_ge_atTop K
  filter_upwards [eventually_gt_atTop (1:ℕ),hGrow,
    eventually_short_variance_split hδ hω₀ hωδ] with n hn hGrow hSplit
  intro g G t hG hG₁ hg htLo htHi N a
  have hN₁ : 1 < N := Nat.one_lt_cast.mpr hn
  have hN := zero_lt_one.trans hN₁
  have hPos (x : ℝ) : 0 < N^x := Real.rpow_pos_of_pos hN _
  have hg₀ : 0 < g := (hPos (δ-1)).trans_le hg
  have ht : 0 < t := (mul_pos (hPos δ) hg₀).trans_le htLo
  have hA : a ≤ t := sub_le_self _ (mul_nonneg hK (hPos _).le)
  have hDelta : K*N^(ω₁-1) ≤ N^(ω-1) := by
    have h := mul_le_mul_of_nonneg_right hGrow (hPos (ω₁-1)).le
    change K*N^(ω₁-1) ≤ N^(ω-ω₁)*N^(ω₁-1) at h
    rw [← Real.rpow_add hN,show ω-ω₁+(ω₁-1)=ω-1 by ring] at h
    exact h
  have hGapScale : N^(2*δ)*g ≤ G^2 := by
    calc
      _ = N^δ*(N^δ*g) := by rw [show 2*δ=δ+δ by ring,Real.rpow_add hN,mul_assoc]
      _ ≤ N^δ*t := mul_le_mul_of_nonneg_left htLo (hPos δ).le
      _ ≤ N^δ*(N^(-δ)*G^2) := mul_le_mul_of_nonneg_left htHi (hPos δ).le
      _ = _ := by rw [← mul_assoc,← Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,one_mul]
  have hGsq : G^2 ≤ G := by nlinarith only [mul_le_mul_of_nonneg_left hG₁ hG.le]
  have hNlarge : N⁻¹ ≤ G^2 := by
    rw [← Real.rpow_neg_one N]
    calc
      _ ≤ N^(δ-1) := Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hδ])
      _ ≤ g := hg
      _ ≤ N^(2*δ)*g := le_mul_of_one_le_left hg₀.le (Real.one_le_rpow hN₁.le (by positivity))
      _ ≤ _ := hGapScale
  have hGsmall : N^(2*d)*g < G :=
    (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hN₁ (by linarith only [hdδ])) hg₀).trans_le
      (hGapScale.trans hGsq)
  have hUpper : t ≤ N^(-d)*G := htHi.trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hN₁.le (neg_le_neg hdδ.le)) hGsq (sq_nonneg G) (hPos (-d)).le)
  refine ⟨hA,hNlarge,(Real.rpow_le_rpow_of_exponent_le hN₁.le (sub_le_sub_right hdδ.le _)).trans hg,
    hGsmall,hUpper,?_⟩
  intro s hs
  have hBefore : t-N^(ω-1) ≤ s := (sub_le_sub_left hDelta _).trans hs.1
  have h := hSplit g G t hG hg htLo htHi
  have hHalf : t/2 ≤ s := h.2.2.1.trans hBefore
  refine ⟨(half_pos ht).trans_le hHalf,hHalf,h.2.2.2.2.1.trans hBefore,?_,h.2.2.2.2.2.2.1.trans hBefore⟩
  exact (hs.2.trans htHi).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hδ])) (sq_nonneg G))

end LevyProbe
