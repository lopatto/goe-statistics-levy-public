module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Splitting a prescribed variance horizon into the old start and the short coupling time. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: a prescribed time in the original window
can be split at a short variance time. The earlier time stays in the
same squared-gap corridor with a smaller exponent, and the coarse free
quantile displacement fits inside the bulk margin. -/
theorem eventually_short_variance_split {δ ω₁ : ℝ} (hδ : 0 < δ) (hω₁ : 0 < ω₁)
    (hGap : ω₁ < 2*δ) :
    ∀ᶠ n : ℕ in atTop, ∀ g G s : ℝ, 0 < G → (n : ℝ)^(δ-1) ≤ g →
      (n : ℝ)^δ*g ≤ s → s ≤ (n : ℝ)^(-δ)*G^2 →
      let t₁ := (n : ℝ)^(ω₁-1)
      let t₀ := s-t₁
      (n : ℝ)⁻¹ < t₁ ∧ t₀+t₁ = s ∧ s/2 ≤ t₀ ∧ t₀ ≤ s ∧
        (n : ℝ)^(δ/2)*g ≤ t₀ ∧ t₀ ≤ (n : ℝ)^(-δ/2)*G^2 ∧
        (1/2 : ℝ)*(n : ℝ)^(2*δ-1) ≤ t₀ ∧
        t₁ ≤ (n : ℝ)^(ω₁-2*δ)*s ∧ 2*Real.sqrt t₁ ≤ G/4 := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRatio := ((tendsto_rpow_neg_atTop (sub_pos.mpr hGap)).comp hCast).eventually_lt_const
    (show 0 < (1/2 : ℝ) by norm_num)
  have hWide := ((tendsto_rpow_neg_atTop hδ).comp hCast).eventually_lt_const
    (show 0 < (1/64 : ℝ) by norm_num)
  have hGrow := ((tendsto_rpow_atTop (half_pos hδ)).comp hCast).eventually_ge_atTop (2 : ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hRatio,hWide,hGrow] with n hn hRatio_n hWide_n hGrow_n
  intro g G s hG hg hsLo hsHi t₁ t₀
  let N : ℝ := n
  have hN₁ : 1 < N := Nat.one_lt_cast.mpr hn
  have hNp : 0 < N := zero_lt_one.trans hN₁
  have hg₀ := (Real.rpow_pos_of_pos hNp _).trans_le hg
  have hT₁ : 0 < t₁ := Real.rpow_pos_of_pos hNp _
  have hS : N^(2*δ-1) ≤ s := by
    calc
      _ = N^δ*N^(δ-1) := by rw [← Real.rpow_add hNp, show δ+(δ-1) = 2*δ-1 by ring]
      _ ≤ N^δ*g := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hNp.le _)
      _ ≤ _ := hsLo
  have hSp := (Real.rpow_pos_of_pos hNp _).trans_le hS
  have hT₁S : t₁ ≤ N^(ω₁-2*δ)*s := by
    calc
      _ = N^(ω₁-2*δ)*N^(2*δ-1) := by
        change N^(ω₁-1) = _
        rw [← Real.rpow_add hNp, show (ω₁-2*δ)+(2*δ-1) = ω₁-1 by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hNp.le _)
  have hRatioSmall : N^(ω₁-2*δ) ≤ 1/2 := by
    change N^(-(2*δ-ω₁)) < (1/2 : ℝ) at hRatio_n
    simpa only [neg_sub] using hRatio_n.le
  have hHalf : t₁ ≤ s/2 := hT₁S.trans
    ((mul_le_mul_of_nonneg_right hRatioSmall hSp.le).trans_eq (by ring))
  have hT₀Low : s/2 ≤ t₀ := by dsimp only [t₀]; linarith only [hHalf]
  have hT₀Hi : t₀ ≤ s := sub_le_self _ hT₁.le
  refine ⟨?_, by dsimp only [t₀]; ring, hT₀Low, hT₀Hi, ?_, ?_, ?_, hT₁S, ?_⟩
  · change N⁻¹ < N^(ω₁-1)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hN₁ (by linarith only [hω₁])
  · have hGrow' : 2 ≤ N^(δ/2) := hGrow_n
    have hSq : N^(δ/2)*N^(δ/2) = N^δ := by
      rw [← Real.rpow_add hNp, show δ/2+δ/2 = δ by ring]
    have hCmp : 2*(N^(δ/2)*g) ≤ s := by
      calc
        _ ≤ N^(δ/2)*(N^(δ/2)*g) := mul_le_mul_of_nonneg_right hGrow' (by positivity)
        _ = N^δ*g := by rw [← mul_assoc,hSq]
        _ ≤ _ := hsLo
    exact (show N^(δ/2)*g ≤ s/2 by linarith only [hCmp]).trans hT₀Low
  · exact (hT₀Hi.trans hsHi).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hδ])) (sq_nonneg _))
  · exact ((mul_le_mul_of_nonneg_left hS (by norm_num)).trans_eq (by ring)).trans hT₀Low
  · have hWide' : N^(-δ) ≤ 1/64 := hWide_n.le
    have hT₁G : t₁ ≤ (G/8)^2 := calc
      _ ≤ s := hHalf.trans (by linarith only [hSp])
      _ ≤ N^(-δ)*G^2 := hsHi
      _ ≤ (1/64)*G^2 := mul_le_mul_of_nonneg_right hWide' (sq_nonneg _)
      _ = _ := by ring
    calc
      _ ≤ 2*Real.sqrt ((G/8)^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT₁G) (by norm_num)
      _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring

end LevyProbe
