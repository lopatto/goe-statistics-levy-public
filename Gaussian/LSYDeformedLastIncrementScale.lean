module

public import Gaussian.LSYDeformedConditionalClock

/-! The final independent increment is admissible for the intermediate regular seed. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The earlier sharp local-law floor and half-width satisfy all short
Gaussian-flow inequalities at the exact independent increment. -/
theorem eventually_lsy_deformedLastIncrementScale
    {d δ τ ω₀ ω₃ : ℝ} (hδ : 0 < δ) (hδd : δ < d) (hτ : 0 < τ)
    (hGap : ω₃ < ω₀) (hLowPower : 5*δ < ω₃) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₃ := N^(ω₃-1)
      let low := N^(4*δ-1)
      ∀ G g s : ℝ, 0 < G → G ≤ 1 → N^(d-1) ≤ g →
        N^d*g ≤ s → s ≤ N^(-d)*G^2 → τ*N^(ω₀-1) ≤ s →
        let r := G/2
        0 < r ∧ r ≤ 1 ∧ N^(δ-1) ≤ low ∧ N^(2*δ)*low < r ∧
          N^δ*low ≤ t₃ ∧ t₃ ≤ N^(-δ)*r^2 ∧ t₃ ≤ N^(-δ)*r := by
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_lsy_deformedConditionalClock hδ hδd hτ hGap,
    eventually_shortRangeConstant_le_nat_rpow 4 (sub_pos.mpr hδd)] with n hn hEarlier hGain
  intro N t₃ low G g s hG hG₁ hg hsLo hsHi hsScale r
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN₁ : 1 < N := one_lt_two.trans_le hN₂
  have hN : 0 < N := zero_lt_one.trans hN₁
  have hr : 0 < r := half_pos hG
  have hr₁ : r ≤ 1 := by unfold r; linarith only [hG₁]
  have hr₂ : r^2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  obtain ⟨ht₃,hHalf,_,_,_,_,_,_⟩ := hEarlier G g s hG hG₁ hg hsLo hsHi hsScale
  have ht₀ : t₃ ≤ s := hHalf.trans (by linarith only [lt_of_lt_of_le ht₃ hHalf])
  have hConst : 4*N^(-d) ≤ N^(-δ) := by
    have h := mul_le_mul_of_nonneg_right hGain (Real.rpow_nonneg hN.le (-d))
    change 4*N^(-d) ≤ N^(d-δ)*N^(-d) at h
    rw [← Real.rpow_add hN,show d-δ+(-d) = -δ by ring] at h
    exact h
  have hUpper : t₃ ≤ N^(-δ)*r^2 := (ht₀.trans hsHi).trans (calc
    _ = (4*N^(-d))*r^2 := by unfold r; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hConst (sq_nonneg r))
  have hUpper' : t₃ ≤ N^(-δ)*r :=
    hUpper.trans (mul_le_mul_of_nonneg_left hr₂ (Real.rpow_nonneg hN.le _))
  have hBelow : N^(δ-1) ≤ low :=
    Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hδ])
  have hLower : N^δ*low ≤ t₃ := by
    unfold low t₃
    rw [← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hLowPower])
  have hPower : N^(2*δ)*low < N^δ*t₃ := by
    unfold low t₃
    rw [← Real.rpow_add hN,← Real.rpow_add hN]
    exact Real.rpow_lt_rpow_of_exponent_lt hN₁ (by linarith only [hLowPower])
  have hRank : N^(2*δ)*low < r :=
    hPower.trans_le (calc
      _ ≤ N^δ*(N^(-δ)*r) := mul_le_mul_of_nonneg_left hUpper' (Real.rpow_nonneg hN.le _)
      _ = _ := by rw [← mul_assoc,← Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,one_mul])
  exact ⟨hr,hr₁,hBelow,hRank,hLower,hUpper,hUpper'⟩

end LevyProbe
