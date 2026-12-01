module

public import Gaussian.TruncatedCauchySpacetimeReplacement

/-! The near-axis T2 error retains the native logarithmic factor and a
strict polynomial power once the two mesoscopic clocks are separated. -/

@[expose] public section
noncomputable section

namespace LevyProbe

theorem deformedShiftT2NearAxis_power_le
    {N t q ell h A s c ξ σ ω₁ ω₃ : ℝ} (hN : 1 ≤ N) (hA : 0 < A)
    (hω₃ : ω₃ ≤ 1) (hc : 0 ≤ c) (hEll : 0 ≤ ell) (hTh : t ≤ h) (hh : h ≤ 1)
    (ht : t=N^(ω₃-1)) (hQ : N^(ω₁-1) ≤ q) (hEllN : ell ≤ c*N^(ξ-1))
    (hs : |s| ≤ N^σ) (hRate : ξ+σ+ω₃/2 < ω₁) :
    let β := (ω₁-ξ-σ-ω₃/2)/2
    |s| * Real.sqrt (N*t)*(ell/q)*(10*A+4+Real.log (h/t)) ≤
      (10*A+4)*c*(2+(1-ω₃)/β)*N^(-β) := by
  intro β
  have hN₀ := zero_lt_one.trans_le hN
  have hβ : 0 < β := by unfold β; linarith only [hRate]
  have ht₀ : 0 < t := ht ▸ Real.rpow_pos_of_pos hN₀ _
  have hq₀ := (Real.rpow_pos_of_pos hN₀ (ω₁-1)).trans_le hQ
  have hRatio : h/t ≤ N^(1-ω₃) := by
    calc
      _ ≤ 1/t := div_le_div_of_nonneg_right hh ht₀.le
      _ = _ := by rw [ht,one_div,← Real.rpow_neg hN₀.le,neg_sub]
  have hLog := two_add_log_ratio_le_rpow hN ht₀ hTh (sub_nonneg.mpr hω₃) hβ hRatio
  have hLog₀ : 0 ≤ Real.log (h/t) := Real.log_nonneg ((one_le_div₀ ht₀).mpr hTh)
  let C := 10*A+4
  let D := 2+(1-ω₃)/β
  have hCD : 0 ≤ C := by unfold C; positivity
  have hLog' : 10*A+4+Real.log (h/t) ≤ C*(D*N^β) := by
    have h₁ : C+Real.log (h/t) ≤ C*(2+Real.log (h/t)) := by
      have h₂ : 0 ≤ (C-1)*Real.log (h/t) := mul_nonneg
        (by unfold C; linarith only [hA]) hLog₀
      nlinarith only [h₂,hCD]
    exact h₁.trans (mul_le_mul_of_nonneg_left hLog hCD)
  have hE : ell/q ≤ c*N^(ξ-ω₁) := by
    calc
      _ ≤ (c*N^(ξ-1))/(N^(ω₁-1)) :=
        div_le_div₀ (by positivity) hEllN (Real.rpow_pos_of_pos hN₀ _) hQ
      _ = _ := by rw [mul_div_assoc,← Real.rpow_sub hN₀]; congr 2; ring
  have hP : N*t=N^ω₃ := by
    rw [ht]
    nth_rewrite 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN₀,show 1+(ω₃-1)=ω₃ by ring]
  have hS : Real.sqrt (N*t)=N^(ω₃/2) := by
    rw [hP,Real.sqrt_eq_rpow,← Real.rpow_mul hN₀.le]
    congr 1
    ring
  have hX := mul_le_mul (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (N*t))) hE
    (div_nonneg hEll hq₀.le) (by positivity)
  refine (mul_le_mul hX hLog' (by positivity) (by positivity)).trans_eq ?_
  rw [hS]
  calc
    _ = C*c*D*(N^σ*N^(ω₃/2)*N^(ξ-ω₁)*N^β) := by ring
    _ = _ := by
      rw [← Real.rpow_add hN₀,← Real.rpow_add hN₀,← Real.rpow_add hN₀]
      congr 2
      unfold β
      ring

end LevyProbe
