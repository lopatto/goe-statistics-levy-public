module

public import Gaussian.GOE
public import Reduction.Eigenvectors
import Gaussian.GOEConditioning
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-! Sign conjugation preserves the Gaussian perturbation of a diagonal start. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

namespace LevyProbe

/-- Round any real coordinate to a sign, agreeing with the coordinate on the two atoms. -/
def realSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem realSign_mul_self (x : ℝ) : realSign x * realSign x = 1 := by
  unfold realSign
  split <;> norm_num

private theorem measurable_realSign : Measurable realSign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

/-- The diagonal orthogonal matrix of signs. -/
def signDiagonal {n : ℕ} (σ : Fin n → ℝ) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal (fun i => realSign (σ i)), (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    simp only [realSign_mul_self, Matrix.diagonal_one])⟩

theorem measurable_signDiagonal (n : ℕ) :
    Measurable (signDiagonal (n := n)) := by
  apply Measurable.subtype_mk
  change Measurable fun σ : Fin n → ℝ => Matrix.diagonal (fun i => realSign (σ i))
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact measurable_realSign.comp (measurable_pi_apply i)
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact measurable_const

/-- Sign conjugation multiplies matrix entries by their two endpoint signs. -/
theorem symmetricFill_orthogonalConjugation_signDiagonal {n : ℕ}
    (σ : Fin n → ℝ) (x : UpperEntries n) (i j : Fin n) :
    symmetricFill (orthogonalConjugation (signDiagonal σ) x) i j =
      realSign (σ i) * symmetricFill x i j * realSign (σ j) := by
  rw [symmetricFill_orthogonalConjugation]
  change (Matrix.diagonal (fun k => realSign (σ k)) * symmetricFill x *
    (Matrix.diagonal (fun k => realSign (σ k)))ᵀ) i j = _
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A diagonal start is fixed by every sign conjugation. -/
theorem orthogonalConjugation_signDiagonal_eq {n : ℕ} (σ : Fin n → ℝ) (x : UpperEntries n)
    (hx : ∀ i j, i ≠ j → symmetricFill x i j = 0) :
    orthogonalConjugation (signDiagonal σ) x = x := by
  funext a
  have hFill (y : UpperEntries n) : symmetricFill y a.1.1 a.1.2 = y a := by
    simp [symmetricFill, min_eq_left a.property, max_eq_right a.property]
  rw [← hFill (orthogonalConjugation (signDiagonal σ) x), ← hFill x,
    symmetricFill_orthogonalConjugation_signDiagonal]
  by_cases hij : a.1.1 = a.1.2
  · rw [hij, mul_right_comm, realSign_mul_self, one_mul]
  · rw [hx _ _ hij, mul_zero, zero_mul]

/-- Simultaneous conjugation is measurable in the signs and in the matrix entries. -/
theorem measurable_orthogonalConjugation_signDiagonal (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × UpperEntries n =>
      orthogonalConjugation (signDiagonal p.1) p.2) := by
  apply Measurable.of_eval
  intro a
  have hVal (y : UpperEntries n) : symmetricFill y a.1.1 a.1.2 = y a := by
    simp [symmetricFill, min_eq_left a.property, max_eq_right a.property]
  have hEntry (p : (Fin n → ℝ) × UpperEntries n) :
      orthogonalConjugation (signDiagonal p.1) p.2 a =
        realSign (p.1 a.1.1) * p.2 a * realSign (p.1 a.1.2) := by
    rw [← hVal (orthogonalConjugation (signDiagonal p.1) p.2),
      symmetricFill_orthogonalConjugation_signDiagonal, hVal p.2]
  simp_rw [hEntry]
  have hEval (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × UpperEntries n =>
      realSign (p.1 i)) :=
    measurable_realSign.comp ((measurable_pi_apply i).comp measurable_fst)
  exact ((hEval _).mul ((measurable_pi_apply a).comp measurable_snd)).mul (hEval _)

/-- Conditional on any signs, a Gaussian perturbation of a fixed diagonal start has the same law. -/
theorem map_prod_gaussianFrom_signDiagonal {n : ℕ} (σlaw : Measure (Fin n → ℝ))
    (x : UpperEntries n) (hx : ∀ i j, i ≠ j → symmetricFill x i j = 0) (s : ℝ) :
    (σlaw.prod (gaussianFrom x s)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
      (p.1, orthogonalConjugation (signDiagonal p.1) p.2)) =
    σlaw.prod (gaussianFrom x s) := by
  let μ := gaussianFrom x s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability x s
  let R (p : (Fin n → ℝ) × UpperEntries n) :=
    (p.1, orthogonalConjugation (signDiagonal p.1) p.2)
  have hR : Measurable R := measurable_fst.prodMk (measurable_orthogonalConjugation_signDiagonal n)
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ p, f p ∂((σlaw.prod μ).map R)) = _
  rw [lintegral_map hf hR, lintegral_prod (fun p => f (R p)) (hf.comp hR).aemeasurable,
    lintegral_prod f hf.aemeasurable]
  refine lintegral_congr fun σ => ?_
  have hfσ : Measurable (fun w : UpperEntries n => f (σ,w)) :=
    hf.comp measurable_prodMk_left
  change (∫⁻ w, f (σ, orthogonalConjugation (signDiagonal σ) w) ∂μ) = _
  rw [← lintegral_map hfσ (orthogonalConjugation (signDiagonal σ)).continuous.measurable]
  simp only [μ, gaussianFrom_map_orthogonalConjugation,
    orthogonalConjugation_signDiagonal_eq σ x hx]

open TauCeti.Probability in
/-- The total sign map acts as the identity almost surely on a Rademacher array. -/
theorem ae_realSign_eq_rademacherArray (n : ℕ) :
    ∀ᵐ σ ∂(Measure.pi fun _ : Fin n => rademacherMeasure), ∀ i, realSign (σ i) = σ i := by
  rw [ae_all_iff]
  intro i
  have hMap := (measurePreserving_eval (fun _ : Fin n => rademacherMeasure) i).map_eq
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hMap] with σ hσ
  change σ i = 1 ∨ σ i = -1 at hσ
  rcases hσ with hσ | hσ <;> rw [hσ] <;> norm_num [realSign]

/-- The resolvent transforms by the two endpoint signs at any nonzero height. -/
theorem resolventEntry_signDiagonal {n : ℕ} (σ : Fin n → ℝ)
    (x : UpperEntries n) (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    resolventEntry (orthogonalConjugation (signDiagonal σ) x) i j E η =
      (realSign (σ i) : ℂ) * resolventEntry x i j E η * (realSign (σ j) : ℂ) := by
  let c (k : Fin n) : ℂ := realSign (σ k)
  let S := Matrix.diagonal c
  have hC (k : Fin n) : c k * c k = 1 := by
    change (realSign (σ k) : ℂ) * (realSign (σ k) : ℂ) = 1
    exact_mod_cast realSign_mul_self (σ k)
  have hSS : S * S = 1 := by
    simp only [S, Matrix.diagonal_mul_diagonal, hC, Matrix.diagonal_one]
  have hInv : S⁻¹ = S := Matrix.inv_eq_left_inv hSS
  have hSh :
      shiftedMatrix (orthogonalConjugation (signDiagonal σ) x) E η =
        S * shiftedMatrix x E η * S := by
    ext a b
    change
      (shiftedMatrix (orthogonalConjugation (signDiagonal σ) x) E η) a b =
        ((Matrix.diagonal c) * shiftedMatrix x E η * (Matrix.diagonal c)) a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [shiftedMatrix, Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    let Z : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun _ => z)
    change
      (symmetricFill (orthogonalConjugation (signDiagonal σ) x) a b : ℂ) - Z a b =
        c a * ((symmetricFill x a b : ℂ) - Z a b) * c b
    rw [symmetricFill_orthogonalConjugation_signDiagonal, Complex.ofReal_mul, Complex.ofReal_mul]
    change c a * (symmetricFill x a b : ℂ) * c b - Z a b =
      c a * ((symmetricFill x a b : ℂ) - Z a b) * c b
    have hZ : c a * Z a b * c b = Z a b := by
      by_cases hab : a = b
      · subst b
        simp only [Z, Matrix.diagonal_apply_eq]
        rw [mul_right_comm, hC, one_mul]
      · simp [Z, Matrix.diagonal_apply_ne _ hab]
    rw [mul_sub, sub_mul, hZ]
  have hM := matrixOf_resolventEntry_eq_inv (orthogonalConjugation (signDiagonal σ) x) E η hη
  rw [hSh, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hInv,
    ← matrixOf_resolventEntry_eq_inv x E η hη, ← Matrix.mul_assoc] at hM
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) hM
  change resolventEntry (orthogonalConjugation (signDiagonal σ) x) i j E η =
    (Matrix.diagonal c * Matrix.of (fun a b => resolventEntry x a b E η) * Matrix.diagonal c) i j at h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  exact h

end LevyProbe
