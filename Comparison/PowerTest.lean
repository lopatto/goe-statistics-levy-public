module

public import Reduction.Contracts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic

/-!
# High-moment tests for the comparison bootstrap

The derivative of every order of x ↦ x^(2p)+1 is bounded by a constant
multiple of the test itself. This is what permits absorption of the derivative
expectation in the one-step comparison.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace LevyProbe

/-- `fpafp`: the nonnegative polynomial used for the high-moment comparison. -/
def powerComparisonTest (p : ℕ) (x : ℝ) : ℝ := x ^ (2*p) + 1

theorem powerComparisonTest_eq_abs (p : ℕ) (x : ℝ) :
    powerComparisonTest p x = |x| ^ (2*p) + 1 := by
  unfold powerComparisonTest
  rw [← abs_pow, abs_of_nonneg ((even_two_mul p).pow_nonneg x)]

theorem one_le_powerComparisonTest (p : ℕ) (x : ℝ) : 1 ≤ powerComparisonTest p x := by
  rw [powerComparisonTest_eq_abs]
  exact le_add_of_nonneg_left (by positivity)

theorem powerComparisonTest_le_of_abs_le (p : ℕ) {x B : ℝ} (hB : |x| ≤ B) :
    powerComparisonTest p x ≤ B ^ (2*p) + 1 := by
  rw [powerComparisonTest_eq_abs]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hB _) le_rfl

private theorem contDiff_powerComparisonTest_real (p : ℕ) : ContDiff ℝ ∞ (powerComparisonTest p) := by
  unfold powerComparisonTest
  fun_prop

/-- `fpafp`: the scalar moment test is smooth as a test in one coordinate. -/
theorem contDiff_powerComparisonTest (p : ℕ) :
    ContDiff ℝ ∞ (fun x : Fin 1 → ℝ => powerComparisonTest p (x 0)) :=
  (contDiff_powerComparisonTest_real p).comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)

private theorem coordinateDerivative_single {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ℓ : ℕ}
    (j : Fin ℓ → Fin 1) (x : Fin 1 → ℝ) :
    coordinateDerivative (fun y => f (y 0)) j x = iteratedDeriv ℓ f (x 0) := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hℓ : (ℓ : ℕ∞ω) ≤ ∞ := (ENat.natCast_lt_of_coe_top_le_withTop le_rfl ℓ).le
  unfold coordinateDerivative
  change iteratedFDeriv ℝ ℓ (f ∘ L) x (fun i => Pi.single (j i) 1) = _
  rw [L.iteratedFDeriv_comp_right hf x hℓ]
  change iteratedFDeriv ℝ ℓ f (x 0) (fun i => L (Pi.single (j i) 1)) = _
  have hdir : (fun i => L (Pi.single (j i) 1)) = fun _ => 1 := by
    funext i
    simp [L, Subsingleton.elim (j i) (0 : Fin 1)]
  rw [hdir, iteratedDeriv_eq_iteratedFDeriv]

private theorem descFactorial_le_factorial (n ℓ : ℕ) : n.descFactorial ℓ ≤ n.factorial := by
  by_cases h : ℓ ≤ n
  · rw [Nat.descFactorial_eq_div h]
    exact Nat.div_le_self _ _
  · rw [Nat.descFactorial_of_lt (lt_of_not_ge h)]
    exact Nat.zero_le _

private theorem abs_iteratedDeriv_powerComparisonTest_le (p ℓ : ℕ) (x : ℝ) :
    |iteratedDeriv ℓ (powerComparisonTest p) x| ≤ ((2*p).factorial : ℝ) * powerComparisonTest p x := by
  let k := 2*p
  have hfac : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [iteratedDeriv_zero, abs_of_nonneg (zero_le_one.trans (one_le_powerComparisonTest p x))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac
      (zero_le_one.trans (one_le_powerComparisonTest p x))
  · have heq : powerComparisonTest p = fun y => 1 + y ^ k := by
      funext y
      simp [powerComparisonTest, k, add_comm]
    conv_lhs => rw [heq, iteratedDeriv_const_add (Nat.pos_of_ne_zero hℓ), iteratedDeriv_pow, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hbounded : |x| ^ (k - ℓ) ≤ powerComparisonTest p x := by
      rw [powerComparisonTest_eq_abs]
      change |x| ^ (k - ℓ) ≤ |x| ^ k + 1
      by_cases hx : 1 ≤ |x|
      · exact (pow_le_pow_right₀ hx (Nat.sub_le _ _)).trans (le_add_of_nonneg_right zero_le_one)
      · exact (pow_le_one₀ (abs_nonneg _) (le_of_not_ge hx)).trans (le_add_of_nonneg_left (by positivity))
    exact mul_le_mul (by exact_mod_cast descFactorial_le_factorial k ℓ) hbounded (by positivity)
      (Nat.cast_nonneg _)

/-- `fpafp`: a uniform derivative-to-moment bound holds at every derivative order. -/
theorem abs_coordinateDerivative_powerComparisonTest_le (p : ℕ) {ℓ : ℕ} (j : Fin ℓ → Fin 1)
    (x : Fin 1 → ℝ) :
    |coordinateDerivative (fun y => powerComparisonTest p (y 0)) j x| ≤
      ((2*p).factorial : ℝ) * powerComparisonTest p (x 0) := by
  rw [coordinateDerivative_single (contDiff_powerComparisonTest_real p)]
  exact abs_iteratedDeriv_powerComparisonTest_le p ℓ (x 0)

/-- `fc0c0`: any fixed slack above the moment exponent absorbs the combinatorial
constant on the corresponding comparison box. -/
theorem eventually_powerComparisonTest_derivative_box (p : ℕ) {β exponent : ℝ}
    (hβ : 0 ≤ β) (hr : (2*p : ℕ) * β < exponent) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ (j : Fin ℓ → Fin 1) (x : Fin 1 → ℝ),
      (∀ a, |x a| ≤ 2 * (n : ℝ) ^ β) →
        |coordinateDerivative (fun y => powerComparisonTest p (y 0)) j x| ≤ (n : ℝ) ^ exponent := by
  let k := 2*p
  let J := (k.factorial : ℝ) * ((2 : ℝ) ^ k + 1)
  let gap := exponent - (k : ℝ) * β
  have hgap : 0 < gap := sub_pos.mpr hr
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ gap) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually (eventually_ge_atTop J)]
    with n hn hJ ℓ j x hx
  let N := (n : ℝ)
  have hN : 1 ≤ N := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hpow : (N ^ β) ^ k = N ^ ((k : ℝ) * β) := by
    rw [mul_comm (k : ℝ) β, Real.rpow_mul_natCast hN'.le]
  have hT : 1 ≤ N ^ ((k : ℝ) * β) := Real.one_le_rpow hN (by positivity)
  calc
    _ ≤ (k.factorial : ℝ) * powerComparisonTest p (x 0) :=
      abs_coordinateDerivative_powerComparisonTest_le p j x
    _ ≤ (k.factorial : ℝ) * ((2 * N ^ β) ^ k + 1) :=
      mul_le_mul_of_nonneg_left (powerComparisonTest_le_of_abs_le p (hx 0)) (by positivity)
    _ ≤ J * N ^ ((k : ℝ) * β) := by
      rw [mul_pow, hpow]
      dsimp only [J]
      have hlin := mul_le_mul_of_nonneg_left hT (show 0 ≤ (k.factorial : ℝ) from Nat.cast_nonneg _)
      nlinarith
    _ ≤ N ^ gap * N ^ ((k : ℝ) * β) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hN']
      change N ^ (gap + (k : ℝ) * β) = N ^ exponent
      congr 1
      dsimp [gap]
      ring

end LevyProbe
