module

public import Gaussian.ShortRangeExteriorForceDerivative
public import Gaussian.ShortRangeKernelStability

/-! Uniform exterior forcing bounds for the shortened label-derivative equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The force derivative in LSY (3.65) is supported on the exterior ranks and bounded
using only the omitted gaps there. Retained or interior small gaps do not enter. -/
theorem norm_shortRangeExteriorDerivative_le_of_omitted_gaps
    {n : ℕ} {T : ℝ} (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n))
    {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ)
    {Z D F : DysonWindowPath n T} (m : C(Icc (0:ℝ) T,ℝ))
    (hGap : ∀ t (i : Fin n), i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i → δ ≤ |Z t i-Z t j|)
    (hFormula : ∀ t i, F t i = if i ∈ ext then
      shortRangeGenerator (shortRangeMaskedComparisonRate (fun i => Finset.univ \ J i) N
        (Z t) (Z t)) (D t) i + m t else 0) :
    ‖F‖ ≤ (2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*‖D‖+‖m‖ := by
  let K := fun i : Fin n => Finset.univ \ J i
  let L := N⁻¹*(δ*δ)⁻¹
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hBound : 0 ≤ (2*N⁻¹*(n:ℝ)*(δ*δ)⁻¹)*‖D‖+‖m‖ := by positivity
  apply (ContinuousMap.norm_le _ hBound).2
  intro t
  let R (i j : Fin n) := if i ∈ ext then shortRangeMaskedComparisonRate K N (Z t) (Z t) i j else 0
  let v (i : Fin n) := if i ∈ ext then m t else 0
  have hR (i j : Fin n) : ‖R i j‖ ≤ L := by
    rw [Real.norm_eq_abs]
    by_cases hi : i ∈ ext
    · by_cases hj : j ∈ K i
      · by_cases hji : j = i
        · subst j
          simpa only [R,ite_eq_left hi,shortRangeMaskedComparisonRate,ite_eq_left hj,
            sub_self,mul_zero,inv_zero,abs_zero] using hL
        · have hLower := hGap t i hi j hj hji
          have hSq : δ*δ ≤ (Z t i-Z t j)*(Z t i-Z t j) := by
            nlinarith only [sq_abs (Z t i-Z t j),mul_self_le_mul_self hδ.le hLower]
          have hPos := (mul_pos hδ hδ).trans_le hSq
          simp only [R,ite_eq_left hi,shortRangeMaskedComparisonRate,ite_eq_left hj]
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN) (inv_nonneg.2 hPos.le))]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hδ hδ) hSq) (inv_nonneg.2 hN)
      · simpa only [R,ite_eq_left hi,shortRangeMaskedComparisonRate,ite_eq_right hj,abs_zero] using hL
    · simpa only [R,ite_eq_right hi,abs_zero] using hL
  have hv : ‖v‖ ≤ ‖m‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    by_cases hi : i ∈ ext
    · simpa only [v,ite_eq_left hi] using ContinuousMap.norm_coe_le_norm m t
    · simpa only [v,ite_eq_right hi,norm_zero] using norm_nonneg m
  have hEq : F t = shortRangeGenerator R (D t)+v := by
    funext i
    rw [hFormula]
    change _ = shortRangeGenerator R (D t) i+v i
    by_cases hi : i ∈ ext
    · simp only [R,v,shortRangeGenerator,ite_eq_left hi]
      rfl
    · simp only [R,v,shortRangeGenerator,ite_eq_right hi,zero_mul,Finset.sum_const_zero,add_zero]
  rw [hEq]
  have hD := ContinuousMap.norm_coe_le_norm D t
  have hGen := norm_shortRangeGenerator_le_of_rate_bound hL hR (D t)
  rw [Fintype.card_fin] at hGen
  have hCoeff : 0 ≤ 2*(n:ℝ)*L := by positivity
  calc
    _ ≤ ‖shortRangeGenerator R (D t)‖+‖v‖ := norm_add_le ..
    _ ≤ (2*(n:ℝ)*L)*‖D t‖+‖m‖ := add_le_add hGen hv
    _ ≤ (2*(n:ℝ)*L)*‖D‖+‖m‖ := add_le_add_left
      (mul_le_mul_of_nonneg_left hD hCoeff) _
    _ = _ := by dsimp [L]; ring

end LevyProbe
