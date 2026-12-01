module

public import Gaussian.ShiftHigherCauchyMoment

/-! The two deletion residuals have the mixed native scales of their
centered Schur denominator and response profiles. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- Bounds on the relevant individual moments give simultaneous second
and fourth moment bounds for the two exact Schur deletion residuals. -/
theorem integral_norm_pow_schurDeletionProducts_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y V : Ω → ℂ}
    (hX₄ : MemLp X 4 μ) (hX₈ : MemLp X 8 μ) (hX₁₆ : MemLp X 16 μ)
    (hY : MemLp Y 4 μ) (hV₄ : MemLp V 4 μ) (hV₈ : MemLp V 8 μ)
    {α β B : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hα₄ : (∫ w, ‖X w‖^4 ∂μ) ≤ α^4) (hα₈ : (∫ w, ‖X w‖^8 ∂μ) ≤ α^8)
    (hα₁₆ : (∫ w, ‖X w‖^16 ∂μ) ≤ α^16) (hβ₄ : (∫ w, ‖Y w‖^4 ∂μ) ≤ β^4)
    (hB₄ : (∫ w, ‖V w‖^4 ∂μ) ≤ B^4) (hB₈ : (∫ w, ‖V w‖^8 ∂μ) ≤ B^8) :
    (∫ w, ‖X w*Y w‖^2 ∂μ) ≤ (α*β)^2 ∧
    (∫ w, ‖X w^2*V w‖^2 ∂μ) ≤ (α^2*B)^2 ∧
    (∫ w, ‖X w^2*V w‖^4 ∂μ) ≤ (α^2*B)^4 := by
  let _ : ENNReal.HolderTriple 16 16 8 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hXX₄ : MemLp (fun w => X w^2) 4 μ := by
    simpa only [pow_two] using hX₈.fun_mul hX₈ (r := 4)
  have hXX₈ : MemLp (fun w => X w^2) 8 μ := by
    simpa only [pow_two] using hX₁₆.fun_mul hX₁₆ (r := 8)
  have hs {v c : ℝ} {k : ℕ} (hc : 0 ≤ c) (hv : v ≤ c^(k*2)) : Real.sqrt v ≤ c^k :=
    (Real.sqrt_le_sqrt hv).trans_eq (by rw [pow_mul,Real.sqrt_sq (pow_nonneg hc _)])
  have H (U W : Ω → ℂ) (hU : MemLp U 4 μ) (hW : MemLp W 4 μ)
      {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hU' : (∫ w, ‖U w‖^4 ∂μ) ≤ x^4) (hW' : (∫ w, ‖W w‖^4 ∂μ) ≤ y^4) :
      (∫ w, ‖U w*W w‖^2 ∂μ) ≤ (x*y)^2 := by
    rw [mul_pow]
    exact (integral_norm_sq_mul_le_sqrt_fourthMoments hU hW).trans
      (mul_le_mul (hs (k := 2) hx hU') (hs (k := 2) hy hW') (Real.sqrt_nonneg _) (sq_nonneg _))
  refine ⟨H X Y hX₄ hY hα hβ hα₄ hβ₄,H (fun w => X w^2) V hXX₄ hV₄
    (sq_nonneg _) hB ?_ hB₄,?_⟩
  · simpa only [norm_pow,← pow_mul] using hα₈
  · rw [mul_pow]
    refine (integral_norm_pow_four_mul_le_sqrt_eighthMoments hXX₈ hV₈).trans ?_
    apply mul_le_mul (hs (k := 4) (sq_nonneg α) _) (hs (k := 4) hB hB₈)
      (Real.sqrt_nonneg _) (pow_nonneg (sq_nonneg α) 4)
    simpa only [norm_pow,← pow_mul] using hα₁₆

/-- A centered moment and its deterministic mean give a bound at the
same moment order without a samplewise envelope. -/
theorem integral_norm_pow_add_const_le_of_centered_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} {k : ℕ} (hX : MemLp X k μ) (c : ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hM : (∫ w, ‖X w‖^k ∂μ) ≤ β^k) :
    (∫ w, ‖c+X w‖^k ∂μ) ≤ (2*(‖c‖+β))^k := by
  let C := ‖c‖+β
  have hC : 0 ≤ C := by positivity
  have h1 (w : Ω) : ‖c+X w‖^k ≤ (2:ℝ)^ (k-1)*(‖c‖^k+‖X w‖^k) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) k).trans
      (add_pow_le (norm_nonneg _) (norm_nonneg _) k)
  have hInt := (integrable_const (‖c‖^k) (μ := μ)).add hX.integrable_norm_pow'
  have hi : (∫ w, ‖c+X w‖^k ∂μ) ≤ (2:ℝ)^(k-1)*(‖c‖^k+β^k) := by
    refine (integral_mono ((memLp_const c).add hX).integrable_norm_pow'
      (hInt.const_mul _) h1).trans ?_
    rw [integral_const_mul,integral_add' (integrable_const _) hX.integrable_norm_pow',
      integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hM) (by positivity)
  cases k with
  | zero => simp
  | succ k =>
    rw [mul_pow,pow_succ]
    refine hi.trans ?_
    simp only [Nat.add_sub_cancel]
    rw [show (2:ℝ)^k*2*(‖c‖+β)^(k+1) = 2^k*((‖c‖+β)^(k+1)*2) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_two]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hβ) _)
      (pow_le_pow_left₀ hβ (le_add_of_nonneg_left (norm_nonneg c)) _)

end LevyProbe
