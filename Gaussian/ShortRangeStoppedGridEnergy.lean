module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Accumulating stopped energy inequalities on deterministic time grids. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: a finite stopped energy grid with centered noise obeys
an expectation bound with an explicit total error. The same estimate holds for a grid
stopped on the first large energy, provided the heights used in the noise are predictable. -/
theorem shortRange_stoppedGrid_expectation_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {t : ℕ → ℝ} (ht : Monotone t) {K : ℝ} (hK : 0 ≤ K)
    (F X R : ℕ → Ω → ℝ) (hF : ∀ j ≤ m, Integrable (F j) P)
    (hF₀ : ∀ j ≤ m, 0 ≤ᵐ[P] F j)
    (hX : ∀ j < m, Integrable (X j) P) (hX₀ : ∀ j < m, (∫ ω, X j ω ∂P) = 0)
    (hR : ∀ j < m, Integrable (R j) P) (hR₀ : ∀ j < m, 0 ≤ᵐ[P] R j)
    (hStep : ∀ j < m, ∀ᵐ ω ∂P,
      F (j+1) ω ≤ (1 + K * (t (j+1) - t j)) * F j ω + X j ω + R j ω) :
    (∫ ω, F m ω ∂P) ≤ Real.exp (K * (t m - t 0)) *
      ((∫ ω, F 0 ω ∂P) + ∑ j ∈ Finset.range m, ∫ ω, R j ω ∂P) := by
  let u (j : ℕ) := ∫ ω, F j ω ∂P
  let e (j : ℕ) := ∫ ω, R j ω ∂P
  let E (j : ℕ) := Real.exp (-K * (t j - t 0))
  have hUn (j : ℕ) (hj : j ≤ m) : 0 ≤ u j := integral_nonneg_of_ae (hF₀ j hj)
  have hEn (j : ℕ) : 0 < E j := Real.exp_pos _
  have hEle (j : ℕ) : E j ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (sub_nonneg.mpr (ht (Nat.zero_le j)))
  have hRec (j : ℕ) (hj : j < m) :
      u (j+1) ≤ (1 + K * (t (j+1) - t j)) * u j + e j := by
    let c := 1 + K * (t (j+1) - t j)
    have hFu : Integrable (fun ω => c * F j ω) P := (hF j hj.le).const_mul c
    have hFX : Integrable (fun ω => c * F j ω + X j ω) P := hFu.add (hX j hj)
    have hRhs : Integrable (fun ω => c * F j ω + X j ω + R j ω) P := hFX.add (hR j hj)
    have hOne := integral_mono_ae (hF (j+1) hj) hRhs (hStep j hj)
    rw [integral_add hFX (hR j hj), integral_add hFu (hX j hj), integral_const_mul,
      hX₀ j hj, add_zero] at hOne
    exact hOne
  have hRecExp (j : ℕ) (hj : j < m) : u (j+1) ≤
      Real.exp (K * (t (j+1) - t j)) * u j + e j :=
    (hRec j hj).trans (add_le_add (mul_le_mul_of_nonneg_right
      (by simpa only [add_comm] using Real.add_one_le_exp (K * (t (j+1) - t j))) (hUn j hj.le)) le_rfl)
  have hDiscount (j : ℕ) (hj : j < m) : E (j+1) * u (j+1) ≤ E j * u j + e j := by
    have hExp : E (j+1) * Real.exp (K * (t (j+1) - t j)) = E j := by
      dsimp [E]
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ E (j+1) * (Real.exp (K * (t (j+1) - t j)) * u j + e j) :=
        mul_le_mul_of_nonneg_left (hRecExp j hj) (hEn _).le
      _ = E j * u j + E (j+1) * e j := by rw [mul_add, ← mul_assoc, hExp]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right (hEle (j+1)) (integral_nonneg_of_ae (hR₀ j hj))
        simpa only [one_mul] using add_le_add le_rfl this
  have hSum : ∀ j ≤ m, E j * u j ≤ u 0 + ∑ i ∈ Finset.range j, e i := by
    intro j
    induction j with
    | zero => simp [E]
    | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ, ← add_assoc]
        exact (hDiscount j hj).trans (add_le_add (ih (Nat.le_of_succ_le hj)) le_rfl)
  have hOut := mul_le_mul_of_nonneg_left (hSum m le_rfl) (Real.exp_pos (K * (t m - t 0))).le
  have hInverse : Real.exp (K * (t m - t 0)) * E m = 1 := by
    dsimp [E]
    rw [← Real.exp_add, show K * (t m - t 0) + -K * (t m - t 0) = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hInverse, one_mul] at hOut
  exact hOut

end LevyProbe
