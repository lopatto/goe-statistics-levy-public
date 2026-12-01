module

public import Gaussian.ShortRangeComparisonExteriorClockLoss
public import Gaussian.ShortRangeComparisonExteriorErrorScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform native growth of the signed residual and its exterior error. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The actual signed drift bound retains its absorbed Dirichlet
energy. Its bulk coefficient costs the sixth growth power and the
exterior contribution is bounded by the inverse particle count. -/
theorem shortRangeComparison_signed_native_envelope
    {N s₀ clock ρhi B C growth gapInv force exteriorValue residual energy bulkWeight
        K C₀ Ktail exponent : ℝ}
    (hN : 1 ≤ N) (h₀ : 0 < s₀) (hMicro : N⁻¹ ≤ s₀)
    (hClock : 0 < clock) (hDensity₀ : 0 ≤ ρhi) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hGap₀ : 0 ≤ gapInv) (hForce₀ : 0 ≤ force) (hGrowth : 1 ≤ growth) (hGrowthSize : growth^2 ≤ N)
    (hBulk : 0 ≤ bulkWeight) (hK : 1 ≤ K) (_hC₀₀ : 0 ≤ C₀) (hKtail : 0 ≤ Ktail)
    (hExponent : 4 ≤ exponent)
    (hClockK : clock⁻¹ ≤ K) (hDensityK : ρhi ≤ K)
    (hB : B ≤ K*growth^2) (hC : C ≤ C₀*growth^2) (hGap : gapInv ≤ K*N)
    (hForce : force ≤ N^exponent)
    (hExterior : exteriorValue ≤ Ktail*N^(-(1+exponent))) :
    let generator := 2*(B/s₀)*gapInv^2+2*ρhi*(B*(s₀⁻¹/(clock*s₀)^2))
    let P := 13+2*(2*K^3+2*K^4)+2*K+2
    |residual+energy| ≤ (1/5:ℝ)*energy+29*C^3*bulkWeight+
      exteriorValue*(13+2*generator+2*gapInv+2*force) →
    |residual+energy| ≤ (1/5:ℝ)*energy+(29*C₀^3)*growth^6*bulkWeight+(Ktail*P)/N := by
  intro generator P hRaw
  have hN₀ := zero_lt_one.trans_le hN
  have hG₂ : 1 ≤ growth^2 := one_le_pow₀ hGrowth
  have hK₀ := zero_le_one.trans hK
  have hSize := shortRangeComparison_exterior_generator_le_of_clock hN₀ h₀ hClock hDensity₀ hB₀ hGap₀ hG₂ hK
    hMicro hClockK hB hGap hDensityK
  have hG : generator ≤ (2*K^3+2*K^4)*N^4 := by
    calc
      _ ≤ (2*K^3+2*K^4)*growth^2*N^3 := hSize
      _ ≤ (2*K^3+2*K^4)*N*N^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGrowthSize (by positivity)) (by positivity)
      _ = _ := by ring
  have hPpow : N^4 ≤ N^exponent := by
    have hFour : N^(4:ℝ) = N^4 := by rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rw [← hFour]
    exact Real.rpow_le_rpow_of_exponent_le hN hExponent
  have hPow : N ≤ N^exponent := by
    simpa only [Real.rpow_one N] using Real.rpow_le_rpow_of_exponent_le hN
      ((by norm_num : (1:ℝ) ≤ 4).trans hExponent)
  have hNpow : 1 ≤ N^exponent := hN.trans hPow
  have hEnv : 13+2*generator+2*gapInv+2*force ≤ P*N^exponent := by
    have hGen := hG.trans (mul_le_mul_of_nonneg_left hPpow (show 0 ≤ 2*K^3+2*K^4 by positivity))
    have hGa := hGap.trans (mul_le_mul_of_nonneg_left hPow hK₀)
    have hTh := mul_le_mul_of_nonneg_left hNpow (by norm_num : (0:ℝ) ≤ 13)
    unfold P
    nlinarith only [hGen,hGa,hTh,hForce]
  have hSmall := shortRangeComparison_exterior_drift_error_le_power hN₀
    (show 0 ≤ 13+2*generator+2*gapInv+2*force by unfold generator; positivity) hKtail hExterior hEnv
  have hDrift : 29*C^3 ≤ (29*C₀^3)*growth^6 := by
    have q := pow_le_pow_left₀ hC₀ hC 3
    exact (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 29)).trans_eq (by ring)
  refine hRaw.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hDrift hBulk)) ?_)
  simpa only [Real.rpow_neg_one,div_eq_mul_inv] using hSmall

end LevyProbe
