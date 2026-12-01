module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact coefficients of the native central T1 estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The actual central T1 profile has one dimension-independent
coefficient, one quartic coefficient and one linear phase coefficient. -/
theorem exists_deformedShiftT1_central_contour_coefficients
    {A b C V W C₄ : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hW : 0 ≤ W) (hC₄ : 0 ≤ C₄) :
    ∃ A₁ A₂ A₃ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      ∀ {N δ : ℝ}, 1 ≤ N → 0 ≤ δ →
      let K := W*N^δ+2
      let Q := K+1
      let C₂ := 128*Q^2*(2*A+1)^2
      let C₃ := 64*Q^3*(A+2)
      let c := 4*A/(b/2)
      c*(2*A)*Real.sqrt C = A₁ ∧
      c*(C₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4) ≤ A₂*N^(4*δ) ∧
      c*(2*A)*Real.sqrt V*(K+4) ≤ A₃*N^δ := by
  let c := 4*A/(b/2)
  let L := W+3
  let R₂ := 128*(2*A+1)^2
  let R₃ := 64*(A+2)*((2*A)^3+(2*A)^2)
  let R₄ := C₄*(4*A)^4
  let A₁ := c*(2*A)*Real.sqrt C
  let A₂ := c*(R₂*L^2+R₃*L^3+R₄*L^4)
  let A₃ := c*(2*A)*Real.sqrt V*(W+6)
  refine ⟨A₁,A₂,A₃,by unfold A₁ c; positivity,by unfold A₂ c R₂ R₃ R₄ L; positivity,
    by unfold A₃ c; positivity,?_⟩
  intro N δ hN hδ K Q C₂ C₃ c'
  have hc : 0 ≤ c := by unfold c; positivity
  let p := N^δ
  have hp : 1 ≤ p := Real.one_le_rpow hN hδ
  have hp₀ := zero_le_one.trans hp
  have hQ₀ : 0 ≤ Q := by unfold Q K; positivity
  have hQ : Q ≤ L*p := by
    have h := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3)
    unfold Q K L
    change W*p+2+1 ≤ (W+3)*p
    nlinarith only [h]
  have hK : K+4 ≤ (W+6)*p := by
    have h := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 6)
    unfold K
    change W*p+2+4 ≤ (W+6)*p
    nlinarith only [h]
  have hPow (j : ℕ) (hj : j ≤ 4) : Q^j ≤ L^j*p^4 := calc
    _ ≤ (L*p)^j := pow_le_pow_left₀ hQ₀ hQ j
    _ = L^j*p^j := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hj) (by unfold L; positivity)
  have hP : p^4 = N^(4*δ) := by
    unfold p
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hN)]
    congr 1
    push_cast
    ring
  refine ⟨rfl,?_,?_⟩
  · change c*(C₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4) ≤ A₂*N^(4*δ)
    rw [← hP]
    calc
      _ = c*(R₂*Q^2+R₃*Q^3+R₄*Q^4) := by unfold R₂ R₃ R₄ C₂ C₃; ring
      _ ≤ c*(R₂*(L^2*p^4)+R₃*(L^3*p^4)+R₄*(L^4*p^4)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hPow 2 (by decide))
          (by unfold R₂; positivity)) (mul_le_mul_of_nonneg_left (hPow 3 (by decide)) (by unfold R₃; positivity)))
          (mul_le_mul_of_nonneg_left (hPow 4 (by decide)) (by unfold R₄; positivity))) hc
      _ = _ := by unfold A₂; ring
  · change c*(2*A)*Real.sqrt V*(K+4) ≤ A₃*p
    exact (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq (by unfold A₃; ring)

end LevyProbe
