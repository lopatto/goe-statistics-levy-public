module

public import Gaussian.ShortRangeOmittedScales
public import Gaussian.ShortRangeOmittedTailEstimate

/-! Conversion of quantitative omitted-force terms to the LSY v4 powers of `N`. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- Balancing the Stieltjes height gives the exact LSY (3.57) scale. The central
endpoint-cell remainder is included in the cutoff term and the outer endpoint-cell
remainder in the square-root term. -/
theorem shortRangeOmitted_balanced_numeric_bound
    {N G ω₀ σ ℓ L C R : ℝ} (hN : 1 ≤ N) (hG : 0 < G) (hω₀ : 0 ≤ ω₀) (hσ : 0 ≤ σ)
    (hSmooth : N^ω₀/N ≤ N^(-σ)*G^2) (hℓ : 0 < ℓ) (hL : 0 < L)
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hRadius : ℓ/(C*N) ≤ L) :
    let η := Real.sqrt (G/N)
    4*C*((R/N)/L)+C/(N*L)+4*C*(η/G)+R/(N*η)+C*((R/N)/η)+C/(N*G) ≤
      (5*C^2)*(R/ℓ)+(6*C+1)*(R/(Real.sqrt (N*G))) := by
  intro η
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hScales := shortRange_balanced_height_scales hN hG hω₀ hσ
    (show (0:ℝ) ≤ 1/4 by norm_num) hSmooth
  obtain ⟨hη,_,_,hS,hBal,hTail⟩ := hScales
  change 0 < η at hη
  change N*η = Real.sqrt (N*G) at hS
  change η/G = _ at hBal
  have hCut : 1/(N*L) ≤ C/ℓ := by
    apply (div_le_div_iff₀ (mul_pos hNp hL) hℓ).2
    have h := (div_le_iff₀ (mul_pos hCp hNp)).1 hRadius
    nlinarith only [h]
  have hA : 4*C*((R/N)/L) ≤ 4*C^2*(R/ℓ) := by
    have h := mul_le_mul_of_nonneg_left hCut (show 0 ≤ 4*C*R by positivity)
    calc
      _ = (4*C*R)*(1/(N*L)) := by rw [div_div]; ring
      _ ≤ (4*C*R)*(C/ℓ) := h
      _ = _ := by ring
  have hB : C/(N*L) ≤ C^2*(R/ℓ) := by
    calc
      _ = C*(1/(N*L)) := by ring
      _ ≤ C*(C/ℓ) := mul_le_mul_of_nonneg_left hCut hCp.le
      _ ≤ C*(C*(R/ℓ)) := by
        have h : 1/ℓ ≤ R/ℓ := div_le_div_of_nonneg_right hR hℓ.le
        have h' := mul_le_mul_of_nonneg_left h hCp.le
        rw [mul_one_div] at h'
        exact mul_le_mul_of_nonneg_left h' hCp.le
      _ = _ := by ring
  have hRoot : 0 < Real.sqrt (N*G) := Real.sqrt_pos.2 (mul_pos hNp hG)
  have hRR : 1 / Real.sqrt (N*G) ≤ R / Real.sqrt (N*G) :=
    div_le_div_of_nonneg_right hR hRoot.le
  have hC₁ : 4*C*(η/G) ≤ 4*C*(R/Real.sqrt (N*G)) := by
    rw [hBal,← one_div]
    exact mul_le_mul_of_nonneg_left hRR (by positivity)
  have hD : R/(N*η) = R/Real.sqrt (N*G) := congrArg (R / ·) hS
  have hE : C*((R/N)/η) = C*(R/Real.sqrt (N*G)) := by rw [div_div,hS]
  have hF : C/(N*G) ≤ C*(R/Real.sqrt (N*G)) := by
    rw [show C/(N*G) = C*(1/(N*G)) by ring]
    exact mul_le_mul_of_nonneg_left (hTail.trans (by simpa only [one_div] using hRR)) hCp.le
  rw [hD,hE]
  linarith only [hA,hB,hC₁,hF]

/-- A time-zero density modulus contributes `k/(N*t₀)`, which is absorbed by the original
outer-scale term because the inner cutoff exponent is smaller. -/
theorem shortRange_cutoff_density_error_le_outer {N ωℓ ωA ω₀ k : ℝ}
    (hN : 1 ≤ N) (hω : ωℓ ≤ ωA) (hk : k ≤ N^ωℓ) :
    let t₀ := N^ω₀/N
    k/(N*t₀) ≤ N^ωA/N^ω₀ := by
  intro t₀
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hPow : 0 < N^ω₀ := Real.rpow_pos_of_pos hNp _
  have ht : N*t₀ = N^ω₀ := by dsimp [t₀]; field_simp
  rw [ht]
  exact div_le_div_of_nonneg_right (hk.trans (shortRange_cutoff_power_le_outer hN hω)) hPow.le

end LevyProbe
