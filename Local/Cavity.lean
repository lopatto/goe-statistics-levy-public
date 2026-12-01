module

public import Local.QuadraticMoments
public import Local.Resolvent
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite cavity second moments for an independent row and its true minor. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

private theorem sum_norm_sq_minorResolvent_le {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    (∑ j : {a : Fin n // a ≠ i}, ∑ k : {a : Fin n // a ≠ i},
      ‖minorResolvent x i E η j k‖ ^ 2) ≤ (n : ℝ) / η^2 := by
  let J := {a : Fin n // a ≠ i}
  have hrow (j : J) :
      (∑ k : J, ‖minorResolvent x i E η j k‖ ^ 2) ≤ 1 / η^2 := by
    rw [minorResolvent_ward x i j E η hη.ne',
      minorResolvent_apply_eq_padded x i j j E η hη.ne']
    calc
      _ ≤ ‖diagonalResolvent (zeroSites x {i}) j E η‖ / η :=
        div_le_div_of_nonneg_right (Complex.im_le_norm _) hη.le
      _ ≤ (1 / η) / η := div_le_div_of_nonneg_right
        (norm_diagonalResolvent_le_inv (zeroSites x {i}) j E η hη) hη.le
      _ = _ := by ring
  have hcard : Fintype.card J ≤ n :=
    (Fintype.card_le_of_injective (f := (Subtype.val : J → Fin n)) Subtype.val_injective).trans_eq
      (Fintype.card_fin n)
  calc
    _ ≤ ∑ _j : J, 1 / η^2 := Finset.sum_le_sum fun j _ => hrow j
    _ = (Fintype.card J : ℝ) / η^2 := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg η)

private theorem sum_offDiagonal_le_ambient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ι → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    (∑ p ∈ orderedOffDiagonalPairs ι, f p.1 p.2) ≤ ∑ a, ∑ b, f a b := by
  rw [← Fintype.sum_prod_type (fun p : ι × ι => f p.1 p.2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hf p.1 p.2)

/-- `tiestimateprobability2`: Ward's identity bounds the conditional cavity
second moment when the independent truncated row entries have variance at most `V`. -/
theorem integral_offDiagonalQuadratic_minor_norm_sq_le {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (μ : {a : Fin n // a ≠ i} → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {V : ℝ}
    (hV : 0 ≤ V)
    (h₀ : ∀ j, ∫ y : ℝ, y ∂(μ j) = 0)
    (h₁ : ∀ j, Integrable (fun y : ℝ => y) (μ j))
    (h₂ : ∀ j, Integrable (fun y : ℝ => y^2) (μ j))
    (h₂V : ∀ j, (∫ y : ℝ, y^2 ∂(μ j)) ≤ V) :
    (∫ row, ‖offDiagonalQuadratic (minorResolvent x i E η) row‖^2 ∂(Measure.pi μ)) ≤
      2 * V^2 * ((n : ℝ) / η^2) := by
  let J := {a : Fin n // a ≠ i}
  let a := minorResolvent x i E η
  let v (j : J) := ∫ y : ℝ, y^2 ∂(μ j)
  have hv (j : J) : 0 ≤ v j := integral_nonneg fun _ => sq_nonneg _
  have ha (j k : J) : a j k = a k j := by
    dsimp [a]
    rw [minorResolvent_apply_eq_padded x i j k E η hη.ne',
      minorResolvent_apply_eq_padded x i k j E η hη.ne']
    exact resolventEntry_symmetric _ _ _ _ _
  rw [integral_offDiagonalQuadratic_norm_sq μ a ha h₀ h₁ h₂]
  have hsum :
      (∑ p ∈ orderedOffDiagonalPairs J, ‖a p.1 p.2‖ ^ 2) ≤ (n : ℝ) / η^2 :=
    (sum_offDiagonal_le_ambient (fun j k : J => ‖a j k‖^2) (fun _ _ => sq_nonneg _)).trans
      (sum_norm_sq_minorResolvent_le x i E η hη)
  calc
    _ ≤ 2 * ∑ p ∈ orderedOffDiagonalPairs J, ‖a p.1 p.2‖^2 * V^2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (by
        rw [pow_two]
        exact mul_le_mul (h₂V p.1) (h₂V p.2) (hv p.2) hV) (sq_nonneg _)
    _ = 2 * V^2 * (∑ p ∈ orderedOffDiagonalPairs J, ‖a p.1 p.2‖^2) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `tiestimateprobability2`: Markov's inequality for the off-diagonal
cavity term at fixed minor, with an explicit second-moment bound. -/
theorem measureReal_offDiagonalQuadratic_minor_tail {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (μ : {a : Fin n // a ≠ i} → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {V d : ℝ} (hV : 0 ≤ V) (hd : 0 < d)
    (h₀ : ∀ j, ∫ y : ℝ, y ∂(μ j) = 0)
    (h₁ : ∀ j, Integrable (fun y : ℝ => y) (μ j))
    (h₂ : ∀ j, Integrable (fun y : ℝ => y^2) (μ j))
    (h₂V : ∀ j, (∫ y : ℝ, y^2 ∂(μ j)) ≤ V) :
    (Measure.pi μ).real {row | d ≤ ‖offDiagonalQuadratic (minorResolvent x i E η) row‖} ≤
      (2 * V^2 * ((n : ℝ) / η^2)) / d^2 := by
  let a := minorResolvent x i E η
  let f row := ‖offDiagonalQuadratic a row‖^2
  have hInt : Integrable f (Measure.pi μ) :=
    integrable_offDiagonalQuadratic_norm_sq μ a h₁ h₂
  have hsub : {row | d ≤ ‖offDiagonalQuadratic a row‖} ⊆ {row | d^2 ≤ f row} :=
    fun row hrow => pow_le_pow_left₀ hd.le hrow _
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg d)).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hInt _).trans
      (integral_offDiagonalQuadratic_minor_norm_sq_le x i E η hη μ hV h₀ h₁ h₂ h₂V))

end LevyProbe
