module

public import Gaussian.ShortRangeEndpointCoefficientScale
public import Gaussian.ShortRangeNoForceAveragePower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final native inverse power with the actual row and profile constants. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The small growth of the actual peak and analytic comparison is
absorbed in the final endpoint power. The original choice `ε₂ = 4εa`
therefore gives `N^(-εa)/(N t₁)`. -/
theorem shortRange_endpoint_native_power
    {N ω₁ ε₂ δ η K nearThreshold peak tail meshConstant profileConstant clockConstant farConstant avgConstant power : ℝ}
    (hN : 1 < N) (hη : 0 ≤ η) (hStep : 17*η ≤ ε₂/4) (hδ : 2*ε₂ ≤ δ) (hK : 1 ≤ K)
    (hMesh : 0 ≤ meshConstant) (hProfile : 0 ≤ profileConstant) (hClock : 0 ≤ clockConstant)
    (_hTail : 0 ≤ tail) (hFar : 0 ≤ farConstant)
    (hMeshK : meshConstant ≤ K) (hProfileK : profileConstant ≤ K) (hClockK : clockConstant ≤ K)
    (hTailK : tail ≤ K) (hAverage : power ≤ 21*N^(-δ)) :
    let G := N^η
    let t₁ := N^(ω₁-1)
    let t₂ := N^(-ε₂)*t₁
    let L := max (peak*(1+(max 1 (2*nearThreshold))^2)) (4*tail)*Real.pi*(1+1/(N*t₂))
    let C₁ := 10*Real.pi*Real.sqrt 2*K^2
    let C₂ := 8*K^2*(1+K)+8*K^2
    1 ≤ N*t₂ → nearThreshold ≤ G^3 → peak ≤ K*G^2 →
    avgConstant ≤ K^2*G^18 → farConstant ≤ K*G^2 →
    ((L*Real.sqrt (2*avgConstant))*Real.sqrt (power/(t₂/t₁))+
      (8*meshConstant*profileConstant*(1+meshConstant)+4*tail*farConstant+4*meshConstant*clockConstant)*
        Real.sqrt (t₂/t₁))/(N*t₁) ≤ (C₁*Real.sqrt 21+C₂)*N^(-ε₂/4)/(N*t₁) := by
  intro G t₁ t₂ L C₁ C₂ hWidth hThreshold hPeak hAvgK hFarK
  have hN₀ := zero_lt_one.trans hN
  have hG : 1 ≤ G := Real.one_le_rpow hN.le hη
  have hK₀ := zero_le_one.trans hK
  have hL : L ≤ 10*Real.pi*K*G^8 := shortRange_endpoint_row_coefficient_le hG hK hThreshold hPeak hTailK hWidth
  have hG₀ := zero_le_one.trans hG
  have hRoot : Real.sqrt (2*avgConstant) ≤ Real.sqrt 2*K*G^9 := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAvgK (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK₀,
      show G^18 = (G^9)^2 by ring,Real.sqrt_sq (by positivity : 0 ≤ G^9)]
    ring
  have hGrowth (m : ℕ) (hm : m ≤ 17) : G^m ≤ N^(ε₂/4) := by
    unfold G
    rw [← Real.rpow_mul_natCast hN₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hη).trans (by
      norm_num
      linarith only [hStep])
  have hFirst : L*Real.sqrt (2*avgConstant) ≤ C₁*N^(ε₂/4) := by
    calc
      _ ≤ (10*Real.pi*K*G^8)*(Real.sqrt 2*K*G^9) := mul_le_mul hL hRoot (by positivity) (by positivity)
      _ = C₁*G^17 := by unfold C₁; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGrowth 17 le_rfl) (by unfold C₁; positivity)
  have hG₂ : 1 ≤ G^2 := one_le_pow₀ hG
  have hD : 8*meshConstant*profileConstant*(1+meshConstant) ≤ 8*K^2*(1+K)*G^2 := by
    calc
      _ ≤ (8*K)*K*(1+K) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hMeshK (by norm_num)) hProfileK hProfile (by positivity))
          (add_le_add le_rfl hMeshK) (by positivity) (by positivity)
      _ = 8*K^2*(1+K) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hG₂
  have hTail' : 4*tail*farConstant ≤ 4*K^2*G^2 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hTailK (by norm_num)) hFarK hFar (by positivity)).trans_eq (by ring)
  have hClock' : 4*meshConstant*clockConstant ≤ 4*K^2*G^2 := by
    calc
      _ ≤ (4*K)*K := mul_le_mul (mul_le_mul_of_nonneg_left hMeshK (by norm_num)) hClockK hClock (by positivity)
      _ = 4*K^2 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hG₂
  have hSecond : (8*meshConstant*profileConstant*(1+meshConstant)+4*tail*farConstant+4*meshConstant*clockConstant) ≤
      C₂*N^(ε₂/4) := by
    calc
      _ ≤ 8*K^2*(1+K)*G^2+4*K^2*G^2+4*K^2*G^2 :=
        add_le_add (add_le_add hD hTail') hClock'
      _ = C₂*G^2 := by unfold C₂; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGrowth 2 (by decide)) (by unfold C₂; positivity)
  exact shortRange_endpoint_coefficient_decay hN hδ (by unfold C₁; positivity) hFirst hSecond hAverage

end LevyProbe
