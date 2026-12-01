module

public import Gaussian.SchurFluctuationMoments

/-! Exact cancellation of complementary-minor terms in Gaussian fluctuation averaging. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate NNReal ENNReal

namespace LevyProbe

private theorem integrable_star_mul_gaussianSchurFluctuation {n : ℕ}
    (u : UpperEntries n) (s : ℝ) (i j : Fin n) (S T : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) :
    Integrable (fun y => star (gaussianSchurFluctuation y s i S E η)*
      gaussianSchurFluctuation y s j T E η) (gaussianFrom u s) := by
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact memLp_one_iff_integrable.1
    (MemLp.fun_mul (memLp_gaussianSchurFluctuation u s i S E η hη).star
      (memLp_gaussianSchurFluctuation u s j T E η hη))

/-- A fluctuation with the second row deleted is orthogonal to the
second row's centered fluctuation, including any fixed further deletions. -/
theorem integral_star_mul_gaussianSchurFluctuation_eq_zero_of_deleted {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin n) (hij : i ≠ j)
    (S T : Finset (Fin n)) (hS : j ∈ S) (E η : ℝ) (hη : 0 < η) :
    (∫ y, star (gaussianSchurFluctuation y s i S E η)*
      gaussianSchurFluctuation y s j T E η ∂(gaussianFrom u s)) = 0 := by
  let μ := gaussianFrom u s
  let f (y : UpperEntries n) := star (gaussianSchurFluctuation y s i S E η)
  have hf : Measurable f := Complex.continuous_conj.measurable.comp
    (measurable_gaussianSchurFluctuation s i S E η hη.ne')
  have hEq (y : UpperEntries n) : f (zeroSites y {j}) = f y :=
    congrArg star (gaussianSchurFluctuation_zeroSites y s i S {j}
      (by simpa only [Finset.mem_singleton] using hij) (Finset.singleton_subset_iff.2 hS) E η)
  have hInt : Integrable (fun y => f (zeroSites y {j})*gaussianSchurFluctuation y s j T E η) μ := by
    simp_rw [hEq]
    exact integrable_star_mul_gaussianSchurFluctuation u s i j S T E η hη
  have h := integral_mul_gaussianSchurFluctuation_eq_zero u hu hs j T E η hη.ne' f hf hInt
  simpa only [hEq] using h

/-- The covariance of distinct one-row fluctuations is exactly the covariance
of their differences from the two-deletion fluctuations. -/
theorem integral_star_mul_gaussianSchurFluctuation_eq_twoDeletion_difference {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin n) (hij : i ≠ j) (E η : ℝ) (hη : 0 < η) :
    let μ := gaussianFrom u s
    let X := fun y => gaussianSchurFluctuation y s i ∅ E η
    let Y := fun y => gaussianSchurFluctuation y s j ∅ E η
    let X' := fun y => gaussianSchurFluctuation y s i {j} E η
    let Y' := fun y => gaussianSchurFluctuation y s j {i} E η
    (∫ y, star (X y)*Y y ∂μ) =
      ∫ y, star (X y-X' y)*(Y y-Y' y) ∂μ := by
  intro μ X Y X' Y'
  let F₁ (y : UpperEntries n) := star (X y)*Y y
  let F₂ (y : UpperEntries n) := star (X y)*Y' y
  let F₃ (y : UpperEntries n) := star (X' y)*Y y
  let F₄ (y : UpperEntries n) := star (X' y)*Y' y
  have h₁ : Integrable F₁ μ := integrable_star_mul_gaussianSchurFluctuation u s i j ∅ ∅ E η hη
  have h₂ : Integrable F₂ μ := integrable_star_mul_gaussianSchurFluctuation u s i j ∅ {i} E η hη
  have h₃ : Integrable F₃ μ := integrable_star_mul_gaussianSchurFluctuation u s i j {j} ∅ E η hη
  have h₄ : Integrable F₄ μ := integrable_star_mul_gaussianSchurFluctuation u s i j {j} {i} E η hη
  have hZero₃ : (∫ y, F₃ y ∂μ) = 0 :=
    integral_star_mul_gaussianSchurFluctuation_eq_zero_of_deleted u hu hs i j hij {j} ∅ (by simp) E η hη
  have hZero₄ : (∫ y, F₄ y ∂μ) = 0 :=
    integral_star_mul_gaussianSchurFluctuation_eq_zero_of_deleted u hu hs i j hij {j} {i} (by simp) E η hη
  have hZero₂ : (∫ y, F₂ y ∂μ) = 0 := by
    have h := integral_star_mul_gaussianSchurFluctuation_eq_zero_of_deleted
      u hu hs j i hij.symm {i} ∅ (by simp) E η hη
    calc
      _ = ∫ y, star (star (Y' y)*X y) ∂μ := by
        congr 1
        funext y
        simp [F₂,star_mul]
      _ = star (∫ y, star (Y' y)*X y ∂μ) := integral_conj
      _ = _ := by rw [h]; simp
  have hVal (y : UpperEntries n) :
      star (X y-X' y)*(Y y-Y' y) = F₁ y-F₂ y-F₃ y+F₄ y := by
    rw [star_sub]
    unfold F₁ F₂ F₃ F₄
    ring
  simp_rw [hVal]
  change (∫ y, F₁ y ∂μ) = ∫ y, ((F₁-F₂-F₃)+F₄) y ∂μ
  rw [integral_add' ((h₁.sub h₂).sub h₃) h₄,integral_sub' (h₁.sub h₂) h₃,integral_sub' h₁ h₂,
    hZero₂,hZero₃,hZero₄]
  simp only [sub_zero,add_zero]

end LevyProbe
