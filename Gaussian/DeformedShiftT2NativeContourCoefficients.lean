module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual T2 pointwise coefficients retain their native dimension powers. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The outside factor is linear in the local-law bound. The two
leading inner coefficients are quadratic and the third is cubic. -/
theorem exists_deformedShiftT2_native_contour_coefficients
    {A b W Cₐ Cᵦ : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hW : 0 ≤ W)
    (hCₐ : 0 ≤ Cₐ) (hCᵦ : 0 ≤ Cᵦ) :
    ∃ K₀ U₀ V₀ R₀ : ℝ, 0 ≤ K₀ ∧ 0 ≤ U₀ ∧ 0 ≤ V₀ ∧ 0 ≤ R₀ ∧
      ∀ {N δ : ℝ}, 1 ≤ N → 0 ≤ δ →
        let K := W*N^δ+2
        let Bₐ := 4*A*Cₐ*(K+1)
        let Bᵦ := Cᵦ*(K+3)
        let C := 4*A*Cₐ*(K+1)/(b/2)
        let U := Bₐ*Bᵦ
        let V := 8*Bₐ^2*b⁻¹
        let R := 8*Bₐ^2*(7+Bᵦ)
        0 ≤ C ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ R ∧
        4*C/(2*Real.pi) ≤ K₀*N^δ ∧ U ≤ U₀*N^(2*δ) ∧ V ≤ V₀*N^(2*δ) ∧ R ≤ R₀*N^(3*δ) := by
  let Lₐ := 4*A*Cₐ*(W+3)
  let Lᵦ := Cᵦ*(W+5)
  let K₀ := 4*(Lₐ/(b/2))/(2*Real.pi)
  let U₀ := Lₐ*Lᵦ
  let V₀ := 8*Lₐ^2*b⁻¹
  let R₀ := 8*Lₐ^2*(7+Lᵦ)
  have hLₐ : 0 ≤ Lₐ := by unfold Lₐ; positivity
  have hLᵦ : 0 ≤ Lᵦ := by unfold Lᵦ; positivity
  refine ⟨K₀,U₀,V₀,R₀,by unfold K₀; positivity,by unfold U₀; positivity,
    by unfold V₀; positivity,by unfold R₀; positivity,?_⟩
  intro N δ hN hδ K Bₐ Bᵦ C U V R
  let p := N^δ
  have hp : 1 ≤ p := Real.one_le_rpow hN hδ
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hK : 0 ≤ K := by unfold K; positivity
  have hBₐ : 0 ≤ Bₐ := by unfold Bₐ; positivity
  have hBᵦ : 0 ≤ Bᵦ := by unfold Bᵦ; positivity
  have hBound (r : ℝ) (hr : 0 ≤ 2+r) : K+r ≤ (W+2+r)*p := by
    have h := mul_le_mul_of_nonneg_left hp hr
    change W*p+2+r ≤ (W+2+r)*p
    nlinarith only [h]
  have hA' : Bₐ ≤ Lₐ*p :=
    (mul_le_mul_of_nonneg_left (hBound 1 (by norm_num)) (show 0 ≤ 4*A*Cₐ by positivity)).trans_eq
      (by unfold Lₐ; ring)
  have hB' : Bᵦ ≤ Lᵦ*p :=
    (mul_le_mul_of_nonneg_left (hBound 3 (by norm_num)) hCᵦ).trans_eq (by unfold Lᵦ; ring)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨hC,by unfold U; positivity,by unfold V; positivity,by unfold R; positivity,?_,?_,?_,?_⟩
  · change 4*(Bₐ/(b/2))/(2*Real.pi) ≤ K₀*p
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hA' (by positivity)) (by norm_num)) (by positivity)).trans_eq ?_
    unfold K₀
    ring
  · change Bₐ*Bᵦ ≤ U₀*N^(2*δ)
    refine (mul_le_mul hA' hB' hBᵦ (by positivity)).trans_eq ?_
    rw [show 2*δ = δ+δ by ring,Real.rpow_add (zero_lt_one.trans_le hN)]
    unfold U₀ p
    ring
  · have hSq : (Lₐ*p)^2 = Lₐ^2*N^(2*δ) := by
      rw [mul_pow,show 2*δ = δ+δ by ring,Real.rpow_add (zero_lt_one.trans_le hN)]
      unfold p
      ring
    have h := pow_le_pow_left₀ hBₐ hA' 2
    rw [hSq] at h
    change 8*Bₐ^2*b⁻¹ ≤ V₀*N^(2*δ)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      (by positivity)).trans_eq (by unfold V₀; ring)
  · have hPlus : 7+Bᵦ ≤ (7+Lᵦ)*p :=
      (add_le_add (show 7 ≤ 7*p from le_mul_of_one_le_right (by norm_num) hp) hB').trans_eq
        (by ring)
    have hP : p*p*p = N^(3*δ) := by
      unfold p
      rw [← Real.rpow_add (zero_lt_one.trans_le hN),← Real.rpow_add (zero_lt_one.trans_le hN)]
      congr 1
      ring
    change 8*Bₐ^2*(7+Bᵦ) ≤ R₀*N^(3*δ)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBₐ hA' 2) (by norm_num))
      hPlus (by positivity) (by positivity)).trans_eq ?_
    rw [← hP]
    unfold R₀
    ring

end LevyProbe
