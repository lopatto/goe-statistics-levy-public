module

public import Gaussian.ShortRangeComparisonActualAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simplifying the actual squared time-average error to LSY's scales. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: the energy, block mass and profile
errors give the squared-average scale of (3.160) for the actual
shortened flow, whose additional force vanishes on the core. -/
theorem shortRangeComparison_average_error_le
    {N t₁ s₀ s₁ ℓ blockSize K sobolev energy mass profile : ℝ}
    (hN : 0 < N) (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ s₁) (h₁t : s₁ ≤ t₁)
    (hSize : 1 ≤ N * s₀) (hℓ : N * t₁ ≤ ℓ) (hBlock : ℓ ≤ blockSize)
    (hK : 0 ≤ K) (hEnergy₀ : 0 ≤ energy) (hMass₀ : 0 ≤ mass) (hProfile₀ : 0 ≤ profile)
    (hSob : sobolev ≤ K / N^2)
    (hEnergy : energy ≤ (K / s₁) * ((Real.sqrt (N * s₀))⁻¹ + s₀ / s₁))
    (hMass : mass ≤ K * ((N * t₁) / ℓ + (N * t₁)⁻¹))
    (hProfile : profile ≤ K * (s₁ / t₁) / (N * t₁)) :
    sobolev * energy / t₁ + (4 * (mass / blockSize)^2 + 2 * profile^2) ≤
      (9 * K^2 / (N * t₁)^2) *
        ((s₁ / t₁)^2 + (N * t₁ / ℓ)^4 +
          (t₁ / s₁) * ((Real.sqrt (N * s₀))⁻¹ + s₀ / s₁)) := by
  let x := N * t₁
  let y := N * s₀
  let G := (t₁ / s₁) * ((Real.sqrt y)⁻¹ + s₀ / s₁)
  let P := (s₁ / t₁)^2
  let L := (x / ℓ)^4
  let C := K^2 / x^2
  have h₁ : 0 < s₁ := h₀.trans_le h₀₁
  have ht : 0 < t₁ := h₁.trans_le h₁t
  have hx : 0 < x := mul_pos hN ht
  have hy : 0 < y := mul_pos hN h₀
  have hyx : y ≤ x := mul_le_mul_of_nonneg_left (h₀₁.trans h₁t) hN.le
  have hℓ₀ : 0 < ℓ := hx.trans_le hℓ
  have hBlock₀ : 0 < blockSize := hℓ₀.trans_le hBlock
  have hX : 1 ≤ x := hSize.trans hyx
  have hℓ₁ : 1 ≤ ℓ := hX.trans hℓ
  have hG : 0 ≤ G := by unfold G; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hEnergyTerm : sobolev * energy / t₁ ≤ C * G := by
    calc
      _ ≤ ((K / N^2) * ((K / s₁) * ((Real.sqrt y)⁻¹ + s₀ / s₁))) / t₁ :=
        div_le_div_of_nonneg_right (mul_le_mul hSob hEnergy hEnergy₀ (by positivity)) ht.le
      _ = _ := by
        unfold C G x
        field_simp [hN.ne',ht.ne',h₁.ne',(Real.sqrt_pos_of_pos hy).ne']
  have hProfileTerm : 2 * profile^2 ≤ 2 * C * P := by
    calc
      _ ≤ 2 * (K * (s₁ / t₁) / x)^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ hProfile₀ (by positivity)).mpr hProfile) (by norm_num)
      _ = _ := by unfold C P; simp only [div_eq_mul_inv,mul_pow]; ring
  have hSqrt₁ : (1 : ℝ) ≤ Real.sqrt y := by
    have h := Real.sqrt_le_sqrt hSize
    rwa [Real.sqrt_one] at h
  have hSqrtY : Real.sqrt y ≤ y := by
    have h := mul_le_mul_of_nonneg_left hSqrt₁ (Real.sqrt_nonneg y)
    rw [mul_one,← pow_two,Real.sq_sqrt hy.le] at h
    exact h
  have hSqrtℓ : Real.sqrt y ≤ ℓ^2 := (hSqrtY.trans (hyx.trans hℓ)).trans
    (by rw [pow_two]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hℓ₁ hℓ₀.le)
  have hTail : (ℓ^2)⁻¹ ≤ G := by
    have hInv : (ℓ^2)⁻¹ ≤ (Real.sqrt y)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos hℓ₀) (Real.sqrt_pos_of_pos hy)).mpr hSqrtℓ
    have hRatio : 1 ≤ t₁ / s₁ := (le_div_iff₀ h₁).2 (by simpa only [one_mul] using h₁t)
    refine hInv.trans ?_
    calc
      (Real.sqrt y)⁻¹ ≤ (Real.sqrt y)⁻¹ + s₀ / s₁ := le_add_of_nonneg_right (by positivity)
      _ ≤ G := le_mul_of_one_le_left (by positivity) hRatio
  have hMassTerm : 4 * (mass / blockSize)^2 ≤ 8 * C * (L + G) := by
    have h := (div_le_div_of_nonneg_left hMass₀ hℓ₀ hBlock).trans (div_le_div_of_nonneg_right hMass hℓ₀.le)
    have hSq := (sq_le_sq₀ (div_nonneg hMass₀ hBlock₀.le) (by positivity)).mpr h
    have hAdd : (x / ℓ + x⁻¹)^2 ≤ 2 * ((x / ℓ)^2 + x⁻¹ ^ 2) := by
      nlinarith only [sq_nonneg (x / ℓ - x⁻¹)]
    have hMult : 4 * (K * (x / ℓ + x⁻¹) / ℓ)^2 ≤
        (4 * K^2 / ℓ^2) * (2 * ((x / ℓ)^2 + x⁻¹ ^ 2)) := by
      rw [div_pow,mul_pow,div_eq_mul_inv]
      calc
        _ = (4 * K^2 / ℓ^2) * (x / ℓ + x⁻¹)^2 := by simp only [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hAdd (by positivity)
    calc
      _ ≤ 4 * (K * (x / ℓ + x⁻¹) / ℓ)^2 := mul_le_mul_of_nonneg_left hSq (by norm_num)
      _ ≤ _ := hMult
      _ = 8 * C * (L + (ℓ^2)⁻¹) := by unfold C L; field_simp [hx.ne',hℓ₀.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hTail) (by positivity)
  change _ ≤ (9 * K^2 / x^2) * (P + L + G)
  have hBase : 9 * K^2 / x^2 = 9 * C := by unfold C; simp only [div_eq_mul_inv]; ring
  rw [hBase]
  have hLP : 0 ≤ C * L := by unfold L; positivity
  have hPP : 0 ≤ C * P := by unfold P; positivity
  nlinarith only [hEnergyTerm,hProfileTerm,hMassTerm,hLP,hPP]

end LevyProbe
