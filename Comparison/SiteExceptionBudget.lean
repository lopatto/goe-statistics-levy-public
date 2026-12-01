module

public import Comparison.SiteDerivativeMass
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! The conditional exceptional-event budget after absorbing the Gaussian cutoffs. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Nat

namespace LevyProbe

/-- The entire bad-event contribution for one site is bounded by the
comparison bad probability and a spare sixth inverse power. -/
theorem comparisonSite_exceptional_budget {α : ℝ} (p : Cutoffs α) (C₀ : ℝ) :
    ∃ r : ℕ, 4 ≤ 2*r ∧ ∃ C > (0 : ℝ), ∀ (law : EntryLaw α) {n m : ℕ} (hn : 0 < n)
      (label : UpperIndex n → Bool) (k : UpperIndex n),
      0 < jointWithGOE law n (labelClass p label) →
      ∀ (E η : Fin m → ℝ) (ε B : ℝ), 0 ≤ B →
      let μ := conditionalLabelLaw p law label
      let bad := comparisonSiteBad p law E η ε k
      let Q := μ.real (comparisonBad p law E η ((n : ℝ)^ε))
      B*(n : ℝ)^(C₀+16)*2^4*(μ.real bad + ((2*r-1)‼ : ℝ)*(2/(n:ℝ))^r) ≤
        B*C*(Q*(n : ℝ)^(C₀+16)+(n : ℝ)^(-6 : ℝ)) := by
  let D := C₀+22
  obtain ⟨A,hA,hTail⟩ := measureReal_conditionalLabelLaw_goe_cutoff_le p D
  obtain ⟨r,hr⟩ := exists_nat_gt (max 2 D)
  have hrD := (le_max_right (2 : ℝ) D).trans hr.le
  have hr₂ : 2 ≤ r := by exact_mod_cast ((le_max_left (2 : ℝ) D).trans hr.le)
  let M := ((2*r-1)‼ : ℝ)*(2 : ℝ)^r
  let C := 16*(1+A+M)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨r, by omega, C, by dsimp [C]; positivity, ?_⟩
  intro law n m hn label k hp E η ε B hB μ bad Q
  let N := (n : ℝ)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hRate : (2/N)^r ≤ 2^r*N^(-D) := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast N r, ← Real.rpow_neg hN₀.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hrD)) (by positivity)
  have hPr : μ.real bad ≤ Q+A*N^(-D) :=
    (measureReal_union_le _ _).trans (add_le_add le_rfl (hTail hn law label k hp))
  have hPow : N^(C₀+16)*N^(-D) = N^(-6 : ℝ) := by
    rw [← Real.rpow_add hN₀]
    congr 1
    dsimp [D]
    ring
  have hF : 0 ≤ B*N^(C₀+16) := mul_nonneg hB (Real.rpow_nonneg hN₀.le _)
  have hMoment := mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg ((2*r-1)‼))
  calc
    _ ≤ (B*N^(C₀+16))*2^4*((Q+A*N^(-D))+M*N^(-D)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add hPr (by simpa only [M, mul_assoc] using hMoment)
    _ = 16*B*(Q*N^(C₀+16)+(A+M)*N^(-6 : ℝ)) := by
      have he := congrArg (fun x : ℝ => 16*B*(A+M)*x) hPow
      linarith only [he, show
        (B*N^(C₀+16))*2^4*(Q+A*N^(-D)+M*N^(-D)) -
          16*B*(Q*N^(C₀+16)+(A+M)*N^(-6 : ℝ)) =
        16*B*(A+M)*(N^(C₀+16)*N^(-D))-16*B*(A+M)*N^(-6 : ℝ) by ring]
    _ ≤ B*C*(Q*N^(C₀+16)+N^(-6 : ℝ)) := by
      have hP : 0 ≤ Q*N^(C₀+16) := mul_nonneg measureReal_nonneg (Real.rpow_nonneg hN₀.le _)
      have hS : 0 ≤ N^(-6 : ℝ) := Real.rpow_nonneg hN₀.le _
      have hMain : Q*N^(C₀+16)+(A+M)*N^(-6 : ℝ) ≤
          (1+A+M)*(Q*N^(C₀+16)+N^(-6 : ℝ)) := by
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left hP (by linarith only [hA,hM]))
          (mul_le_mul_of_nonneg_right (by linarith) hS)
      exact (mul_le_mul_of_nonneg_left hMain (by positivity : 0 ≤ 16*B)).trans_eq (by dsimp [C]; ring)

end LevyProbe
