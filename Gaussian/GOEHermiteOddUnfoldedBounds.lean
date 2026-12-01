module

public import Gaussian.GOEHermiteOddKernelBounds

/-! The odd unfolded matrix entries and their corrections relative to the
preceding even kernel at the same microscopic scale. -/

@[expose] public section

noncomputable section

open Set TauCeti

namespace LevyProbe

private theorem goeHermiteMicroscopicScale_sq_mul_le {n : ℕ} (hn : 0 < n) :
    goeHermiteMicroscopicScale n ^ 2 * (n : ℝ) ≤ Real.pi ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg (goeHermiteMicroscopicScale_pos hn).le (Real.sqrt_nonneg _))
    (goeHermiteMicroscopicScale_mul_sqrt_le hn) 2
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using h

/-- Uniform central-window envelope for every unfolded odd kernel entry,
with linear dependence on the unfolded coordinate separation. -/
theorem exists_norm_goeOddHermiteUnfoldedKernel_le :
    ∃ C ≥ 0, ∀ {p : ℕ}, Even p → ∀ {x y : ℝ},
      |goeHermiteMicroscopicScale (p + 1) * x| ≤ 1 / 2 →
      |goeHermiteMicroscopicScale (p + 1) * y| ≤ 1 / 2 → ∀ i j : Fin 2,
      ‖goeOddHermiteUnfoldedKernel p x y i j‖ ≤ C * (1 + |x - y|) := by
  obtain ⟨D, hD, hBound⟩ := exists_abs_goeOddHermiteBlocks_le
  let C := D * Real.pi + D * Real.pi ^ 2 + 1 / 2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun {p} hp {x y} hx hy i j => ?_⟩
  let d := goeHermiteMicroscopicScale (p + 1)
  let R := Real.sqrt ((p : ℝ) + 1)
  have hd : 0 < d := goeHermiteMicroscopicScale_pos (Nat.succ_pos p)
  have hds : d * R ≤ Real.pi := by
    simpa only [d, R, Nat.cast_add, Nat.cast_one] using
      goeHermiteMicroscopicScale_mul_sqrt_le (n := p + 1) (Nat.succ_pos p)
  have hd₂ : d ^ 2 * ((p : ℝ) + 1) ≤ Real.pi ^ 2 := by
    simpa only [d, Nat.cast_add, Nat.cast_one] using
      goeHermiteMicroscopicScale_sq_mul_le (n := p + 1) (Nat.succ_pos p)
  have hS {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
      |d * goeOddHermiteS p u v| ≤ D * Real.pi := by
    rw [abs_mul, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (hBound hp hu hv).1 hd.le).trans ?_
    have h := mul_le_mul_of_nonneg_left hds hD
    change d * (D * R) ≤ _
    linarith only [h]
  have hSD : |d ^ 2 * goeOddHermiteSD p (d * x) (d * y)| ≤ D * Real.pi ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
    refine (mul_le_mul_of_nonneg_left (hBound hp hx hy).2.1 (sq_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_left hd₂ hD
    linarith only [h]
  have hIS : |goeOddHermiteIS p (d * x) (d * y) - goeKernelSign x y| ≤
      D * Real.pi * |x - y| + 1 / 2 := by
    have hSign : |goeKernelSign x y| ≤ 1 / 2 := by unfold goeKernelSign; split_ifs <;> norm_num
    refine (abs_sub _ _).trans (add_le_add ((hBound hp hx hy).2.2.trans ?_) hSign)
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hds hD) (abs_nonneg (x - y))
    change D * R * (d * |x - y|) ≤ _
    linarith only [h]
  have hC₁ : C ≤ C * (1 + |x - y|) := by
    nlinarith only [mul_nonneg hC (abs_nonneg (x - y))]
  have hTop : D * Real.pi ≤ C := by
    unfold C
    linarith only [mul_nonneg hD (sq_nonneg Real.pi)]
  have hRight : D * Real.pi ^ 2 ≤ C := by unfold C; nlinarith only [mul_nonneg hD Real.pi_pos.le]
  have hBot : D * Real.pi * |x - y| + 1 / 2 ≤ C * (1 + |x - y|) := by
    have h := mul_le_mul_of_nonneg_right hTop (abs_nonneg (x - y))
    have hHalf : 1 / 2 ≤ C := by
      unfold C
      linarith only [mul_nonneg hD Real.pi_pos.le, mul_nonneg hD (sq_nonneg Real.pi)]
    linarith only [h, hHalf]
  fin_cases i <;> fin_cases j
  · simpa [goeOddHermiteUnfoldedKernel, d, Real.norm_eq_abs] using (hS hx hy).trans (hTop.trans hC₁)
  · simpa [goeOddHermiteUnfoldedKernel, d, Real.norm_eq_abs] using hSD.trans (hRight.trans hC₁)
  · simpa [goeOddHermiteUnfoldedKernel, d, Real.norm_eq_abs] using hIS.trans hBot
  · simpa [goeOddHermiteUnfoldedKernel, d, Real.norm_eq_abs] using (hS hy hx).trans (hTop.trans hC₁)

/-- The preceding even kernel at the microscopic scale of the odd size. -/
def goeEvenHermiteKernelAtOddScale (p : ℕ) (x y : ℝ) (i j : Fin 2) : ℝ :=
  let d := goeHermiteMicroscopicScale (p + 1)
  if i = 0 then
    if j = 0 then d * goeHermiteS p (d * x) (d * y) else d ^ 2 * goeHermiteSD p (d * x) (d * y)
  else
    if j = 0 then goeHermiteIS p (d * x) (d * y) - goeKernelSign x y
    else d * goeHermiteS p (d * y) (d * x)

/-- The odd kernel differs from the preceding even one, at the odd scale,
by order `N^(-1/2)` uniformly in the central strip at bounded separation. -/
theorem exists_norm_goeOddHermiteUnfoldedKernel_sub_evenScale_le :
    ∃ C ≥ 0, ∀ {p : ℕ}, Even p → ∀ {x y : ℝ},
      |goeHermiteMicroscopicScale (p + 1) * x| ≤ 1 / 2 →
      |goeHermiteMicroscopicScale (p + 1) * y| ≤ 1 / 2 → ∀ i j : Fin 2,
      ‖goeOddHermiteUnfoldedKernel p x y i j - goeEvenHermiteKernelAtOddScale p x y i j‖ ≤
        (1 + |x - y|) * C * (Real.sqrt (p + 1 : ℕ))⁻¹ := by
  obtain ⟨D, hD, hDiff⟩ := exists_abs_goeOddHermiteBlocks_sub_even_le
  let C := D * Real.pi + D * Real.pi ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun {p} hp {x y} hx hy i j => ?_⟩
  let d := goeHermiteMicroscopicScale (p + 1)
  let R := Real.sqrt (p + 1 : ℕ)
  have hd : 0 < d := goeHermiteMicroscopicScale_pos (Nat.succ_pos p)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR₂ : R ^ 2 = ((p + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hR₁ : 1 ≤ R := by
    have hN : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos p)
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hRN : R ≤ ((p + 1 : ℕ) : ℝ) := by nlinarith only [hR₁, hR₂, hR.le]
  have hd₁ : d ≤ Real.pi * R⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hR]
    exact goeHermiteMicroscopicScale_mul_sqrt_le (Nat.succ_pos p)
  have hd₂ : d ^ 2 ≤ Real.pi ^ 2 * R⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hR]
    exact (mul_le_mul_of_nonneg_left hRN (sq_nonneg d)).trans
      (goeHermiteMicroscopicScale_sq_mul_le (Nat.succ_pos p))
  have hs : 0 ≤ |x - y| := abs_nonneg _
  have hC₁ : D * Real.pi ≤ C := by
    unfold C
    linarith only [mul_nonneg hD (sq_nonneg Real.pi)]
  have hC₂ : D * Real.pi ^ 2 ≤ C := by unfold C; nlinarith only [mul_nonneg hD Real.pi_pos.le]
  have hCommon (q : ℝ) (hq : q ≤ 1 + |x - y|) :
      q * C * R⁻¹ ≤ (1 + |x - y|) * C * R⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hC) (inv_nonneg.mpr hR.le)
  have hS {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
      |d * goeOddHermiteS p u v - d * goeHermiteS p u v| ≤ (1 + |x - y|) * C * R⁻¹ := by
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    calc
      _ ≤ d * D := mul_le_mul_of_nonneg_left (hDiff hp hu hv).1 hd.le
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hd₁ hD
        have h' := mul_le_mul_of_nonneg_right hC₁ (inv_nonneg.mpr hR.le)
        have h'' := hCommon 1 (by linarith)
        nlinarith only [h, h', h'']
  have hSD : |d ^ 2 * goeOddHermiteSD p (d * x) (d * y) - d ^ 2 * goeHermiteSD p (d * x) (d * y)| ≤
      (1 + |x - y|) * C * R⁻¹ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg d)]
    calc
      _ ≤ d ^ 2 * D := mul_le_mul_of_nonneg_left (hDiff hp hx hy).2.1 (sq_nonneg _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hd₂ hD
        have h' := mul_le_mul_of_nonneg_right hC₂ (inv_nonneg.mpr hR.le)
        have h'' := hCommon 1 (by linarith)
        nlinarith only [h, h', h'']
  have hIS : |(goeOddHermiteIS p (d * x) (d * y) - goeKernelSign x y) -
      (goeHermiteIS p (d * x) (d * y) - goeKernelSign x y)| ≤
      (1 + |x - y|) * C * R⁻¹ := by
    rw [sub_sub_sub_cancel_right]
    refine (hDiff hp hx hy).2.2.trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁ hD) hs
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (inv_nonneg.mpr hR.le)) hs
    have h'' := hCommon |x - y| (by linarith)
    nlinarith only [h, h', h'']
  fin_cases i <;> fin_cases j
  · simpa [goeOddHermiteUnfoldedKernel, goeEvenHermiteKernelAtOddScale, d, R, Real.norm_eq_abs] using hS hx hy
  · simpa [goeOddHermiteUnfoldedKernel, goeEvenHermiteKernelAtOddScale, d, R, Real.norm_eq_abs] using hSD
  · simpa [goeOddHermiteUnfoldedKernel, goeEvenHermiteKernelAtOddScale, d, R, Real.norm_eq_abs] using hIS
  · simpa [goeOddHermiteUnfoldedKernel, goeEvenHermiteKernelAtOddScale, d, R, Real.norm_eq_abs] using hS hy hx

end LevyProbe
