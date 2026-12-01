module

public import Gaussian.GOEPfaffian

/-! De Bruijn integration over all even coordinates of a common product measure. -/

@[expose] public section

noncomputable section

open Equiv Matrix MeasureTheory
open scoped BigOperators

namespace LevyProbe

variable {k : ℕ} {X : Type*} [MeasurableSpace X]

private def pairedCoordinates : (Fin k → X × X) ≃ᵐ (GOEPairedIndex k → X) where
  toFun x c := if c.2 = 0 then (x c.1).1 else (x c.1).2
  invFun x i := (x (i, 0), x (i, 1))
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext c
    rcases c with ⟨i, j⟩
    fin_cases j <;> simp
  measurable_toFun := measurable_pi_iff.mpr fun c => by
    change Measurable (fun x : Fin k → X × X => if c.2 = 0 then (x c.1).1 else (x c.1).2)
    split
    · exact measurable_fst.comp (measurable_pi_apply c.1)
    · exact measurable_snd.comp (measurable_pi_apply c.1)
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (i, 0)).prodMk (measurable_pi_apply (i, 1))

variable {μ : Measure X} [SigmaFinite μ]

private theorem measurePreserving_pairedCoordinates :
    MeasurePreserving pairedCoordinates
      (Measure.pi fun _ : Fin k => μ.prod μ) (Measure.pi fun _ : GOEPairedIndex k => μ) := by
  refine ⟨pairedCoordinates.measurable,
    (Measure.pi_eq (μ := fun _ : GOEPairedIndex k => μ) (fun s _ => ?_)).symm⟩
  have hp : (pairedCoordinates : (Fin k → X × X) → (GOEPairedIndex k → X)) ⁻¹'
      Set.pi Set.univ s = Set.pi Set.univ (fun i => s (i, 0) ×ˢ s (i, 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
      Prod.forall, Fin.forall_fin_two]
    change (∀ i, (if (0 : Fin 2) = 0 then (x i).1 else (x i).2) ∈ s (i, 0) ∧
      (if (1 : Fin 2) = 0 then (x i).1 else (x i).2) ∈ s (i, 1)) ↔ _
    simp
  rw [MeasurableEquiv.map_apply, hp, Measure.pi_pi, Fintype.prod_prod_type]
  simp_rw [Measure.prod_prod, Fin.prod_univ_two]

/-- The integral of the evaluation determinant times the Pfaffian of a pair kernel
is the factorial of the number of coordinates times the Pfaffian of its pair moments.
The pair kernel may be skew, with atoms allowed in the underlying measure. -/
theorem integral_det_evaluationMatrix_mul_goePfaffian (f : GOEPairedIndex k → X → ℝ)
    (w : X → X → ℝ)
    (hf : ∀ p q, Integrable (fun y : X × X => f p y.1 * f q y.2 * w y.1 y.2) (μ.prod μ)) :
    (∫ x : GOEPairedIndex k → X, (evaluationMatrix f x).det *
      goePfaffian (Matrix.of fun i j => w (x i) (x j)) ∂(Measure.pi fun _ => μ)) =
      ((Fintype.card (GOEPairedIndex k)).factorial : ℝ) *
        goePfaffian
          (Matrix.of fun p q => ∫ y : X × X, f p y.1 * f q y.2 * w y.1 y.2 ∂(μ.prod μ)) := by
  let ν : Measure (GOEPairedIndex k → X) := Measure.pi fun _ => μ
  let N : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ)
  let G : (GOEPairedIndex k → X) → ℝ := fun x => (evaluationMatrix f x).det *
    ∏ i : Fin k, w (x (i, 0)) (x (i, 1))
  let T (σ : Perm (GOEPairedIndex k)) (x : GOEPairedIndex k → X) : ℝ :=
    (evaluationMatrix f x).det *
      (((σ.sign : ℤ) : ℝ) * ∏ i : Fin k, w (x (σ (i, 0))) (x (σ (i, 1))))
  let B : Matrix (GOEPairedIndex k) (GOEPairedIndex k) ℝ :=
    Matrix.of fun p q => ∫ y : X × X, f p y.1 * f q y.2 * w y.1 y.2 ∂(μ.prod μ)
  have hp : MeasurePreserving pairedCoordinates (Measure.pi fun _ : Fin k => μ.prod μ) ν :=
    measurePreserving_pairedCoordinates
  have hcoord (x : Fin k → X × X) :
      G (pairedCoordinates x) = (goePairedEvaluation f Prod.fst Prod.snd x).det *
        ∏ i : Fin k, w (x i).1 (x i).2 := by
    simp [G, pairedCoordinates, goePairedEvaluation]
  have hG : Integrable G ν := by
    apply (hp.integrable_comp_emb pairedCoordinates.measurableEmbedding).mp
    rw [show G ∘ ⇑pairedCoordinates = fun x : Fin k → X × X =>
      (goePairedEvaluation f Prod.fst Prod.snd x).det *
        ∏ i : Fin k, w (x i).1 (x i).2 from funext hcoord]
    exact integrable_det_goePairedEvaluation_mul_prod f Prod.fst Prod.snd
      (fun y : X × X => w y.1 y.2) hf
  have hIG : (∫ x, G x ∂ν) = N * goePfaffian B := by
    rw [← hp.integral_comp' G]
    simp only [hcoord]
    exact integral_det_goePairedEvaluation_mul_prod f Prod.fst Prod.snd
      (fun y : X × X => w y.1 y.2) hf
  let e (σ : Perm (GOEPairedIndex k)) : (GOEPairedIndex k → X) ≃ᵐ (GOEPairedIndex k → X) :=
    (MeasurableEquiv.piCongrLeft (fun _ => X) σ).symm
  have he (σ : Perm (GOEPairedIndex k)) : MeasurePreserving (e σ) ν ν :=
    (measurePreserving_piCongrLeft (fun _ => μ) σ).symm _
  have hApply (σ : Perm (GOEPairedIndex k)) (x : GOEPairedIndex k → X) (j : GOEPairedIndex k) :
      e σ x j = x (σ j) := by
    let E := MeasurableEquiv.piCongrLeft (fun _ => X) σ
    change (E.symm x) j = x (σ j)
    calc
      (E.symm x) j = E (E.symm x) (σ j) :=
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => X) σ (E.symm x) j).symm
      _ = x (σ j) := by rw [E.apply_symm_apply]
  have hTG (σ : Perm (GOEPairedIndex k)) (x : GOEPairedIndex k → X) : T σ x = G (e σ x) := by
    have hmat : evaluationMatrix f (e σ x) = (evaluationMatrix f x).submatrix id σ := by
      ext i j
      simp [evaluationMatrix, hApply]
    simp only [T, G, hmat, Matrix.det_permute', hApply]
    ring
  have hT (σ : Perm (GOEPairedIndex k)) : Integrable (T σ) ν := by
    rw [show T σ = G ∘ e σ from funext (hTG σ)]
    exact ((he σ).integrable_comp_emb (e σ).measurableEmbedding).mpr hG
  have hIT (σ : Perm (GOEPairedIndex k)) : (∫ x, T σ x ∂ν) = N * goePfaffian B := by
    simp only [hTG]
    exact ((he σ).integral_comp' G).trans hIG
  have hExpand (x : GOEPairedIndex k → X) :
      (evaluationMatrix f x).det * goePfaffian (Matrix.of fun i j => w (x i) (x j)) =
        N⁻¹ * ∑ σ : Perm (GOEPairedIndex k), T σ x := by
    simp only [goePfaffian, Matrix.of_apply, T, N, ← Finset.mul_sum]
    ring
  have hN : N ≠ 0 := by
    dsimp [N]
    positivity
  change (∫ x, (evaluationMatrix f x).det *
      goePfaffian (Matrix.of fun i j => w (x i) (x j)) ∂ν) = _ * goePfaffian B
  simp_rw [hExpand]
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ => hT σ)]
  simp_rw [hIT]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  calc
    _ = N⁻¹ * ((↑(Fintype.card (GOEPairedIndex k)).factorial : ℝ) * N * goePfaffian B) := by ring
    _ =
        ((Fintype.card (GOEPairedIndex k)).factorial : ℝ) *
          (N * N⁻¹) * goePfaffian B := by ring
    _ = _ := by rw [mul_inv_cancel₀ hN, mul_one]

end LevyProbe
