module

public import Gaussian.ShiftFourier
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Derivatives of the compact inverse Gaussian multiplier, with uniform variance dependence. -/

@[expose] public section

noncomputable section

open scoped ContDiff BigOperators ENat

namespace LevyProbe

private theorem norm_iteratedDeriv_id_le_max (n : ℕ) {x S : ℝ} (hx : |x| ≤ S) :
    ‖iteratedDeriv n id x‖ ≤ max 1 S := by
  rw [iteratedDeriv_id]
  split_ifs with h₀ h₁
  · rw [Real.norm_eq_abs]
    exact hx.trans (le_max_right _ _)
  · simpa only [norm_one] using le_max_left (1 : ℝ) S
  · rw [norm_zero]
    exact zero_le_one.trans (le_max_left (1 : ℝ) S)

/-- On a fixed frequency interval, the order-`n` derivative of `exp(a * x^2)`
loses only a polynomial of order `n` in `a` beyond the exponential on that interval. -/
theorem exists_norm_iteratedDeriv_exp_sq_le (S : ℝ) (_hS : 0 ≤ S) (n : ℕ) :
    ∃ C ≥ 0, ∀ (a : ℝ), 0 ≤ a → ∀ x : ℝ, |x| ≤ S →
      ‖iteratedDeriv n (fun t : ℝ => Real.exp (a * t ^ 2)) x‖ ≤
        C * (1 + a) ^ n * Real.exp (a * S ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, fun a ha x hx => ?_⟩
      simp only [iteratedDeriv_zero, id_eq, pow_zero, mul_one, one_mul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hSq := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hSq
      exact mul_le_mul_of_nonneg_left hSq ha
    | succ n =>
      have hInd (i : Fin (n + 1)) := ih (n - i.val) (Nat.lt_succ_of_le (Nat.sub_le _ _))
      choose C hC hBound using hInd
      let M := max 1 S
      have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
      let D (i : Fin (n + 1)) : ℝ := ((n.choose i.val : ℕ) : ℝ) * M * C i
      refine ⟨2 * ∑ i, D i, mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_), ?_⟩
      · exact mul_nonneg (mul_nonneg (by positivity) hM) (hC i)
      intro a ha x hx
      let e (t : ℝ) := Real.exp (a * t ^ 2)
      have he : ContDiff ℝ n e := by unfold e; fun_prop
      have hid : ContDiffAt ℝ n (id : ℝ → ℝ) x := contDiff_id.contDiffAt
      have hDeriv : deriv e = fun t => 2 * a * ((id : ℝ → ℝ) * e) t := by
        funext t
        have hExp := (((hasDerivAt_id t).pow 2).const_mul a).exp
        convert hExp.deriv using 1 <;> simp [e] <;> ring
      change ‖iteratedDeriv (n + 1) e x‖ ≤ _
      rw [iteratedDeriv_succ', hDeriv, iteratedDeriv_const_mul_field,
        iteratedDeriv_mul hid he.contDiffAt, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        (n.choose i : ℝ) * iteratedDeriv i id x * iteratedDeriv (n - i) e x) (n + 1)]
      have hPow (i : Fin (n + 1)) : (1 + a) ^ (n - i.val) ≤ (1 + a) ^ n :=
        pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      have hTerm (i : Fin (n + 1)) :
          ‖(n.choose i.val : ℝ) * iteratedDeriv i.val id x * iteratedDeriv (n - i.val) e x‖ ≤
            D i * ((1 + a) ^ n * Real.exp (a * S ^ 2)) := by
        have hI := norm_iteratedDeriv_id_le_max i.val hx
        have hE := hBound i a ha x hx
        have hEn : ‖iteratedDeriv (n - i.val) e x‖ ≤ C i * (1 + a) ^ n *
            Real.exp (a * S ^ 2) := hE.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPow i) (hC i)) (Real.exp_nonneg _))
        rw [norm_mul, norm_mul, Real.norm_eq_abs (n.choose i.val : ℝ), abs_of_nonneg (by positivity)]
        calc
          _ ≤ ((n.choose i.val : ℝ) * M) * (C i * (1 + a) ^ n * Real.exp (a * S ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hI (by positivity)) hEn (norm_nonneg _)
              (mul_nonneg (by positivity) hM)
          _ = _ := by unfold D; ring
      calc
        _ ≤ (2 * a) * ∑ i : Fin (n + 1),
            ‖(n.choose i.val : ℝ) * iteratedDeriv i.val id x * iteratedDeriv (n - i.val) e x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (2 * a) * ∑ i, D i * ((1 + a) ^ n * Real.exp (a * S ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hTerm i) (by positivity)
        _ = (2 * ∑ i, D i) * (a * (1 + a) ^ n * Real.exp (a * S ^ 2)) := by
          rw [← Finset.sum_mul]
          ring
        _ ≤ _ := by
          rw [pow_succ' (1 + a)]
          have hSum : 0 ≤ 2 * ∑ i, D i :=
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
              mul_nonneg (mul_nonneg (by positivity) hM) (hC i))
          have hGrowth : a * (1 + a) ^ n * Real.exp (a * S ^ 2) ≤
              (1 + a) * (1 + a) ^ n * Real.exp (a * S ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith : a ≤ 1 + a) (by positivity)) (Real.exp_nonneg _)
          exact (mul_le_mul_of_nonneg_left hGrowth hSum).trans_eq (by ring)

/-- The same derivative bound holds after embedding the real multiplier in `ℂ`. -/
theorem exists_norm_iteratedDeriv_complex_exp_sq_le (S : ℝ) (hS : 0 ≤ S) (n : ℕ) :
    ∃ C ≥ 0, ∀ (a : ℝ), 0 ≤ a → ∀ x : ℝ, |x| ≤ S →
      ‖iteratedDeriv n (fun t : ℝ => (↑(Real.exp (a * t ^ 2)) : ℂ)) x‖ ≤
        C * (1 + a) ^ n * Real.exp (a * S ^ 2) := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_iteratedDeriv_exp_sq_le S hS n
  refine ⟨C, hC, fun a ha x hx => ?_⟩
  have hExp : ContDiffAt ℝ n (fun t : ℝ => Real.exp (a * t ^ 2)) x := by fun_prop
  simp only [← norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hBound ⊢
  have hIso := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (i := n) hExp
    (show (n : ℕ∞ω) ≤ n from le_rfl)
  rw [show (fun t : ℝ => (↑(Real.exp (a * t ^ 2)) : ℂ)) =
    Complex.ofRealLI ∘ (fun t : ℝ => Real.exp (a * t ^ 2)) from rfl, hIso]
  exact hBound a ha x hx

end LevyProbe
