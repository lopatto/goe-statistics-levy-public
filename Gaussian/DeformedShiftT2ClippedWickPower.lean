module

public import Gaussian.DeformedShiftT2ClippedWickProduct
public import Gaussian.TruncatedCauchySpacetimeReplacement

/-! The clipped pair of Wick contours has a positive polynomial rate at
the native bounded-factor heat clock. -/

@[expose] public section
noncomputable section

namespace LevyProbe

theorem deformedShiftT2ClippedWick_power_le
    {N K K₀ t ell q h s ω₁ δ σ : ℝ} (hN : 1 ≤ N)
    (hK₀ : 0 ≤ K) (hδ : 0 ≤ δ) (hK : K ≤ K₀*N^δ) (hs : |s| ≤ N^σ)
    (hRate : 2*δ+σ < ω₁)
    (hEllN : N⁻¹ ≤ ell) (hEllQ : ell ≤ q) (hQt : q ≤ t) (hth : t ≤ h) (hh₁ : h ≤ 1)
    (hQ : N^(ω₁-1) ≤ q) :
    let ε := (ω₁-2*δ-σ)/4
    (K+3)^2*|s| /(N*q)*(1+Real.log (t/q))*(1+Real.log (h/ell)) ≤
      (K₀+3)^2*(2+1/ε)^2*N^(-2*ε) := by
  intro ε
  have hN₀ := zero_lt_one.trans_le hN
  have hε : 0 < ε := by unfold ε; linarith only [hRate]
  have hEll : 0 < ell := (inv_pos.mpr hN₀).trans_le hEllN
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hh := ht.trans_le hth
  have hRatio : h/ell ≤ N := by
    calc
      _ ≤ 1/ell := div_le_div_of_nonneg_right hh₁ hEll.le
      _ = ell⁻¹ := one_div _
      _ ≤ (N⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hN₀) hEllN
      _ = _ := inv_inv _
  have hRatio' : t/q ≤ N := calc
    _ ≤ h/ell := div_le_div₀ hh.le hth hEll hEllQ
    _ ≤ _ := hRatio
  let D := 2+1/ε
  have hLog₁ : 0 ≤ Real.log (t/q) := Real.log_nonneg ((one_le_div₀ hq).mpr hQt)
  have hLog₂ : 0 ≤ Real.log (h/ell) :=
    Real.log_nonneg ((one_le_div₀ hEll).mpr (hEllQ.trans (hQt.trans hth)))
  have hLog₁' : 1+Real.log (t/q) ≤ D*N^ε :=
    (by linarith : 1+Real.log (t/q) ≤ 2+Real.log (t/q)).trans
      (two_add_log_ratio_le_rpow (D:=1) hN hq hQt zero_le_one hε (by simpa only [Real.rpow_one] using hRatio'))
  have hLog₂' : 1+Real.log (h/ell) ≤ D*N^ε :=
    (by linarith : 1+Real.log (h/ell) ≤ 2+Real.log (h/ell)).trans
      (two_add_log_ratio_le_rpow (D:=1) hN hEll (hEllQ.trans (hQt.trans hth)) zero_le_one hε
        (by simpa only [Real.rpow_one] using hRatio))
  have hδN : 1 ≤ N^δ := Real.one_le_rpow hN hδ
  have hK' : (K+3)^2 ≤ (K₀+3)^2*(N^δ)^2 := by
    have h := add_le_add hK (mul_le_mul_of_nonneg_left hδN (by norm_num : (0:ℝ) ≤ 3))
    rw [mul_one] at h
    have h₁ : K+3 ≤ (K₀+3)*N^δ := h.trans_eq (by ring)
    exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq (mul_pow _ _ _)
  have hPow : N*N^(ω₁-1)=N^ω₁ := by
    nth_rewrite 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN₀,show 1+(ω₁-1)=ω₁ by ring]
  have hInv : (N*q)⁻¹ ≤ N^(-ω₁) := by
    rw [Real.rpow_neg hN₀.le,← hPow]
    exact inv_anti₀ (mul_pos hN₀ (Real.rpow_pos_of_pos hN₀ _)) (mul_le_mul_of_nonneg_left hQ hN₀.le)
  have hI := mul_le_mul (mul_le_mul hK' hs (abs_nonneg s) (by positivity)) hInv (by positivity) (by positivity)
  have hAll := mul_le_mul (mul_le_mul hI hLog₁' (by positivity) (by positivity))
    hLog₂' (by positivity) (by positivity : 0 ≤ ((K₀+3)^2*(N^δ)^2*N^σ*N^(-ω₁))*(D*N^ε))
  have hExponents : (N^δ)^2*N^σ*N^(-ω₁)*(N^ε)^2 = N^(-2*ε) := by
    rw [← Real.rpow_mul_natCast hN₀.le,← Real.rpow_mul_natCast hN₀.le]
    push_cast
    rw [← Real.rpow_add hN₀,← Real.rpow_add hN₀,← Real.rpow_add hN₀]
    congr 1
    unfold ε
    ring
  rw [div_eq_mul_inv]
  refine hAll.trans_eq ?_
  calc
    _ = (K₀+3)^2*D^2*((N^δ)^2*N^σ*N^(-ω₁)*(N^ε)^2) := by ring
    _ = _ := by rw [hExponents]

end LevyProbe
