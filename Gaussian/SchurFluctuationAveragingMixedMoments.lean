module

public import Gaussian.SchurFluctuationAveragingCavityMomentBounds
public import Gaussian.SchurFluctuationAveragingSingletonCover

/-! Convert a mixed deletion bound on coefficients to the required Gaussian
Schur moment, including for a conjugate factor. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

namespace LevyProbe

/-- The alternating difference of an arbitrarily masked Schur coefficient. -/
def alternatingSchurCoefficient {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S D : Finset (Fin n)) (E η : ℝ) :
    Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ :=
  ∑ V ∈ D.powerset, ((-1 : ℂ)^V.card) • excludedSchurCoefficient y i (S ∪ V) E η

/-- A Frobenius bound for a mixed difference transfers to the matching
moment of the actual masked Schur fluctuation or its conjugate. -/
theorem integral_norm_pow_gaussianSchurFluctuation_alternatingDifference_le_of_good
    {n : ℕ} (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s) (S D : Finset (Fin n)) (E η : ℝ) (hη : 0 < η)
    {k : ℕ} (hk : 0 < k) (conjugate : Bool)
    (G : Set (UpperEntries n)) (hG : MeasurableSet G)
    {b B : ℝ} (hb : 0 ≤ b)
    (hGood : ∀ y ∈ G, ‖alternatingSchurCoefficient y i S D E η‖ ≤ b)
    (hGlobal : ∀ y, ‖alternatingSchurCoefficient y i S D E η‖ ≤ B) :
    let μ := gaussianFrom u s
    let a := s / (n : ℝ)
    let Z (M : Finset (Fin n)) (y : UpperEntries n) :=
      if conjugate then star (gaussianSchurFluctuation y s i M E η)
      else gaussianSchurFluctuation y s i M E η
    (∫ y, ‖maskAlternatingDifference (fun M => Z M y) S D‖^k ∂μ) ≤
      2 * Real.exp 1 * (k.factorial : ℝ) * (200000 * a)^k *
        (b^k + B^k * μ.real Gᶜ) := by
  intro μ a Z
  have hRow := integral_norm_pow_gaussianSchurFluctuation_sum_le_of_good
    u hu i hs E η hη hk D.powerset (fun V => S ∪ V) (fun V => (-1 : ℂ)^V.card)
    G hG hb hGood hGlobal
  have hStar (y : UpperEntries n) :
      maskAlternatingDifference (fun M => star (gaussianSchurFluctuation y s i M E η)) S D =
        star (maskAlternatingDifference (fun M => gaussianSchurFluctuation y s i M E η) S D) := by
    unfold maskAlternatingDifference
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro V _
    rw [star_mul]
    simp only [star_pow,star_neg,star_one]
    ring
  by_cases hc : conjugate
  · simp_rw [Z,ite_eq_left hc,hStar,norm_star]
    exact hRow
  · simp_rw [Z,ite_eq_right hc]
    exact hRow

end LevyProbe
