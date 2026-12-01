module

public import Reduction.Contracts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Derivatives of the product test in the conditional comparison

Differentiation in one coordinate removes that coordinate from a squarefree
monomial. Differentiation in an absent coordinate returns zero. Thus every
iterated coordinate derivative has magnitude at most the original degree bound.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace LevyProbe

private theorem contDiff_partialProduct {m : ℕ} (s : Finset (Fin m)) :
    ContDiff ℝ ∞ (fun x : Fin m → ℝ => ∏ i ∈ s, x i) :=
  contDiff_prod fun i _ => contDiff_apply ℝ (fun _ : Fin m => ℝ) i

private theorem fderiv_partialProduct_single {m : ℕ} (s : Finset (Fin m)) (i : Fin m)
    (x : Fin m → ℝ) :
    fderiv ℝ (fun y : Fin m → ℝ => ∏ j ∈ s, y j) x (Pi.single i 1) =
      if i ∈ s then ∏ j ∈ s.erase i, x j else 0 := by
  rw [(hasFDerivAt_finsetProd (𝕜 := ℝ) (u := s) (x := x)).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  by_cases h : i ∈ s
  · rw [ite_eq_left h, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · exact fun hi => (hi h).elim
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun heq => h (heq ▸ hj)
    simp [hji]

/-- `gtestimate`: the product of the projected resolvent coordinates is a smooth test. -/
theorem contDiff_coordinateProduct (m : ℕ) : ContDiff ℝ ∞ (fun x : Fin m → ℝ => ∏ i, x i) :=
  contDiff_partialProduct Finset.univ

private theorem coordinateDerivative_succ {m ℓ : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (j : Fin (ℓ + 1) → Fin m) (x : Fin m → ℝ) :
    coordinateDerivative F j x =
      fderiv ℝ (fun y => coordinateDerivative F (fun k : Fin ℓ => j k.succ) y) x
        (Pi.single (j 0) 1) := by
  have hℓ : (ℓ : ℕ∞ω) < ∞ := ENat.natCast_lt_of_coe_top_le_withTop le_rfl ℓ
  have hd := (hF.differentiable_iteratedFDeriv hℓ).differentiableAt (x := x)
  unfold coordinateDerivative
  exact hd.iteratedFDeriv_succ_apply_left'

private theorem coordinateDerivative_partialProduct {m ℓ : ℕ} (s : Finset (Fin m))
    (j : Fin ℓ → Fin m) :
    (fun x => coordinateDerivative (fun y : Fin m → ℝ => ∏ i ∈ s, y i) j x) = 0 ∨
    ∃ t ⊆ s, (fun x => coordinateDerivative (fun y : Fin m → ℝ => ∏ i ∈ s, y i) j x) =
      fun x => ∏ i ∈ t, x i := by
  induction ℓ with
  | zero =>
    right
    refine ⟨s, Finset.Subset.refl s, funext fun x => ?_⟩
    exact iteratedFDeriv_zero_apply _
  | succ ℓ ih =>
    let j' (k : Fin ℓ) := j k.succ
    have hstep (x : Fin m → ℝ) :
        coordinateDerivative (fun y : Fin m → ℝ => ∏ i ∈ s, y i) j x =
          fderiv ℝ (fun y => coordinateDerivative (fun z : Fin m → ℝ => ∏ i ∈ s, z i) j' y) x
            (Pi.single (j 0) 1) :=
      coordinateDerivative_succ (contDiff_partialProduct s) j x
    rcases ih j' with hz | ⟨t, hts, ht⟩
    · left
      funext x
      rw [hstep, hz, fderiv_zero]
      rfl
    · by_cases hmem : j 0 ∈ t
      · right
        refine ⟨t.erase (j 0), (Finset.erase_subset _ _).trans hts, funext fun x => ?_⟩
        rw [hstep, ht, fderiv_partialProduct_single, ite_eq_left hmem]
      · left
        funext x
        rw [hstep, ht, fderiv_partialProduct_single, ite_eq_right hmem]
        rfl

/-- `gtestimate`: every order of coordinate derivative is bounded on a box of
radius B by B to the power m, with no factorial factor and with B at least one. -/
theorem abs_coordinateDerivative_product_le {m ℓ : ℕ} (j : Fin ℓ → Fin m) (x : Fin m → ℝ)
    {B : ℝ} (hB : 1 ≤ B) (hx : ∀ i, |x i| ≤ B) :
    |coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j x| ≤ B ^ m := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  rcases coordinateDerivative_partialProduct Finset.univ j with hz | ⟨s, _, hs⟩
  · have hz' := congrFun hz x
    change coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j x = 0 at hz'
    rw [hz', abs_zero]
    positivity
  · have hp := congrFun hs x
    change coordinateDerivative (fun y : Fin m → ℝ => ∏ i, y i) j x = ∏ i ∈ s, x i at hp
    rw [hp, Finset.abs_prod]
    calc
      _ ≤ ∏ _i ∈ s, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hx i)
      _ = B ^ s.card := by simp
      _ ≤ _ := pow_le_pow_right₀ hB (by simpa using Finset.card_le_univ s)

end LevyProbe
