module

public import Gaussian.SchurFluctuationAveragingNormalizedSchur
public import Gaussian.SchurFluctuationAveragingMixedMoments
import Gaussian.SchurFluctuationAveragingSandwichBound
import Gaussian.SchurFluctuationAveragingMixed
import Gaussian.SchurFluctuationAveragingPathCancellation

/-! Arbitrary-order mixed Schur deletions gain one off-diagonal factor
for every deletion beyond the first. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

namespace LevyProbe

/-- Quantitative mixed Schur deletion bound for every nonempty active set.
A first deletion uses Ward's inverse-height bound, and each further
deletion gains a normalized off-diagonal factor. -/
theorem norm_alternatingSchurCoefficient_le_of_correlations {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S T : Finset (Fin n)) (hTS : Disjoint T S) (hiT : i ∉ T) (hT : T.Nonempty)
    (E η : ℝ) (hη : 0 < η) {θ : ℝ} (hθ : 0 ≤ θ) (hSmall : (T.card : ℝ)*θ ≤ 1/2) :
    let A := excludedSchurCoefficient y i S E η
    (∀ j k : {a : Fin n // a ≠ i}, j.val ∈ T → k.val ∈ T → j ≠ k →
      ‖A j k‖ ≤ θ*Real.sqrt (‖A j j‖*‖A k k‖)) →
    ‖alternatingSchurCoefficient y i S T E η‖ ≤
      2^(T.card+1)*(T.card : ℝ)^(T.card+1)*θ^(T.card-1)/η := by
  intro A hCorr
  let J := {a : Fin n // a ≠ i}
  let v : T → J := fun j => ⟨j.val,fun e => hiT (e ▸ j.property)⟩
  let P := normalizedSchurColumns A v
  let K := normalizedSchurPerturbation A v
  let d (j : T) := (schurPivotPhase A v j)⁻¹
  let P' (U : Finset (Fin n)) := Matrix.of fun a j => if j.val ∈ U then P a j else 0
  let K' (U : Finset (Fin n)) := Matrix.of fun j l => if j.val ∈ U ∧ l.val ∈ U then K j l else 0
  let C (U : Finset (Fin n)) := P' U*(1-K' U)⁻¹*diagonal d*(P' U)ᵀ
  have hMask (j : T) : (v j).val ∉ S := fun h => Finset.disjoint_left.mp hTS j.property h
  have hNum (j : T) : A (v j) (v j) ≠ 0 := by
    have hEq : A (v j) (v j) = diagonalResolvent (zeroSites y (insert i S)) j E η := by
      simp [A,v,excludedSchurCoefficient,diagonalResolvent,hMask j]
    rw [hEq]
    intro hz
    have hp := diagonalResolvent_im_pos (zeroSites y (insert i S)) j E η hη
    simp only [hz,Complex.zero_im,lt_self_iff_false] at hp
  have hv : Function.Injective v := by
    intro a b hab
    exact Subtype.ext (congrArg (fun t : J => t.val) hab)
  have hD (j : T) : ‖d j‖ ≤ 1 := by
    unfold d
    rw [norm_inv,norm_schurPivotPhase_eq_one A v j (hNum j),inv_one]
  have hCol (j : T) : Real.sqrt (∑ a, ‖P a j‖^2) ≤ Real.sqrt η⁻¹ := by
    apply sqrt_sum_norm_sq_normalizedSchurColumns_le A v j (hNum j) hη
    rw [sum_norm_sq_excludedSchurCoefficient_column y i S (v j) (hMask j) E η hη]
    exact div_le_div_of_nonneg_right (Complex.im_le_norm _) hη.le
  have hK (j k : T) : ‖K j k‖ ≤ θ :=
    norm_normalizedSchurPerturbation_le A v j k (hNum j) (hNum k) hθ
      (fun hjk => hCorr (v j) (v k) j.property k.property (hv.ne hjk))
  have hRows (U : Finset (Fin n)) (j : T) : (∑ k, ‖K' U j k‖) ≤ (T.card : ℝ)*θ := by
    calc
      _ ≤ ∑ _k : T, θ := Finset.sum_le_sum fun k _ => by
        by_cases h : j.val ∈ U ∧ k.val ∈ U
        · simpa [K',h] using hK j k
        · simpa [K',h] using hθ
      _ = _ := by simp [nsmul_eq_mul]
  have hRep (U : Finset (Fin n)) (hU : U ∈ T.powerset) :
      IsUnit (1-K' U).det ∧ A-excludedSchurCoefficient y i (S ∪ U) E η = C U :=
    excludedSchurCoefficient_sub_union_eq_normalized y i S T hTS hiT E η hη U
      (Finset.mem_powerset.mp hU)
  have hTail := norm_alternating_masked_inverse_sandwich_le
    T hT P d K (q := (T.card : ℝ)*θ) (C := Real.sqrt η⁻¹)
    (by positivity) hSmall (Real.sqrt_nonneg _) hD hCol
    (fun U hU => (hRep U hU).1) (fun U _ => hRows U)
  change ‖∑ U ∈ T.powerset, ((-1 : ℂ)^U.card) • C U‖ ≤
    2^(T.card+1)*(T.card : ℝ)^2*((T.card : ℝ)*θ)^(T.card-1)*(Real.sqrt η⁻¹)^2 at hTail
  have hSigns : (∑ U ∈ T.powerset, (-1 : ℂ)^U.card) = 0 := by
    have h := sum_powerset_sign_mul_sum_short_paths_eq_zero T 0
      (Finset.card_pos.mpr hT) (fun _ => (1 : ℂ))
    simpa using h
  have hConst : (∑ U ∈ T.powerset, ((-1 : ℂ)^U.card) • A) = 0 := by
    rw [← Finset.sum_smul,hSigns,zero_smul]
  have hAlt : alternatingSchurCoefficient y i S T E η =
      -(∑ U ∈ T.powerset, ((-1 : ℂ)^U.card) • C U) := by
    unfold alternatingSchurCoefficient
    calc
      _ = ∑ U ∈ T.powerset, ((-1 : ℂ)^U.card) • (A-C U) := by
        apply Finset.sum_congr rfl
        intro U hU
        rw [← (hRep U hU).2,sub_sub_cancel]
      _ = _ := by
        simp only [smul_sub,Finset.sum_sub_distrib,hConst,zero_sub]
  rw [hAlt,norm_neg]
  refine hTail.trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr hη.le)]
  have hEx : 2+(T.card-1) = T.card+1 := by have := Finset.card_pos.mpr hT; omega
  calc
    _ = 2^(T.card+1)*((T.card : ℝ)^2*(T.card : ℝ)^(T.card-1))*θ^(T.card-1)*η⁻¹ := by ring
    _ = _ := by rw [← pow_add,hEx]; ring

end LevyProbe
