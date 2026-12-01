module

public import Gaussian.SchurFluctuationAveragingCancellation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum

/-! The weighted even moment as a sum over labeled Schur fluctuation products. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The left labels select a Schur fluctuation and the right labels its conjugate. -/
def schurMomentConjugate {p : ℕ} : Fin p ⊕ Fin p → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

/-- The exact even moment expansion with deterministic complex weights. -/
theorem ofReal_integral_norm_pow_weightedGaussianSchurSum_eq {n : ℕ}
    (u : UpperEntries n) (s E η : ℝ) (hη : 0 < η) (w : Fin n → ℂ) (p : ℕ) :
    let μ := gaussianFrom u s
    let X (i : Fin n) (y : UpperEntries n) := gaussianSchurFluctuation y s i ∅ E η
    ((∫ y, ‖∑ i, w i * X i y‖ ^ (2 * p) ∂μ : ℝ) : ℂ) =
      ∑ f : (Fin p ⊕ Fin p) → Fin n,
        (∏ a, if schurMomentConjugate a then star (w (f a)) else w (f a)) *
        ∫ y, (∏ a, if schurMomentConjugate a then star (X (f a) y) else X (f a) y) ∂μ := by
  intro μ X
  let A := Fin p ⊕ Fin p
  let c : A → Bool := schurMomentConjugate
  let V (a : A) (i : Fin n) := if c a then star (w i) else w i
  let Y (a : A) (i : Fin n) (y : UpperEntries n) := if c a then star (X i y) else X i y
  let W (f : A → Fin n) := ∏ a, V a (f a)
  let F (f : A → Fin n) (y : UpperEntries n) := ∏ a, Y a (f a) y
  have hInt (f : A → Fin n) : Integrable (fun y => W f * F f y) μ := by
    have h := integrable_prod_gaussianSchurFluctuation u s E η hη Finset.univ f (fun _ => ∅) c
    exact h.const_mul _
  have hPoint (y : UpperEntries n) :
      ((‖∑ i, w i * X i y‖ ^ (2 * p) : ℝ) : ℂ) = ∑ f, W f * F f y := by
    let z := ∑ i, w i * X i y
    have hL (a : Fin p) : (∑ i, V (Sum.inl a) i * Y (Sum.inl a) i y) = z := by
      rfl
    have hR (a : Fin p) : (∑ i, V (Sum.inr a) i * Y (Sum.inr a) i y) = star z := by
      simp only [V,Y,c,schurMomentConjugate,Sum.elim_inr,ite_true]
      simp only [z,star_sum,star_mul,mul_comm]
    have hZ : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_pow,starRingEnd_apply] using Complex.mul_conj' z
    calc
      _ = z ^ p * (star z) ^ p := by
        change ((‖z‖ ^ (2 * p) : ℝ) : ℂ) = _
        rw [← mul_pow,hZ,Complex.ofReal_pow,Complex.ofReal_pow,pow_mul]
      _ = ∏ a : A, ∑ i, V a i * Y a i y := by
        rw [Fintype.prod_sum_type]
        simp only [hL,hR,Finset.prod_const,Fintype.card_fin,Finset.card_univ]
      _ = ∑ f, W f * F f y := by
        rw [Fintype.prod_sum]
        simp only [W,F,Finset.prod_mul_distrib]
  change ((∫ y, ‖∑ i, w i * X i y‖ ^ (2 * p) ∂μ : ℝ) : ℂ) =
    ∑ f, W f * ∫ y, F f y ∂μ
  rw [← integral_complex_ofReal]
  simp_rw [hPoint]
  rw [integral_finsetSum _ (fun f _ => hInt f)]
  simp_rw [integral_const_mul]

end LevyProbe
