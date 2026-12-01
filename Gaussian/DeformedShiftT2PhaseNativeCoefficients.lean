module

public import Gaussian.DeformedShiftT2PhaseHeightBalance
public import Gaussian.DeformedShiftNativeSchurMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured Taylor and reciprocal errors have the exact phase height profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The squared Schur fluctuation scale loses one power of the
Schur floor, with the native Ward factor in its remaining height. -/
theorem sq_deformedShiftSchurScale_le_time_height {N t A y : ℝ} (hN : 0 < N) (ht : 0 < t)
    (hA : 1 ≤ A) (hy : 0 < y) :
    deformedShiftSchurScale N t y^2 ≤ 4*A*t*(y+t/(2*A))/(N*y) := by
  let X := t/Real.sqrt (N*y)
  let Y := Real.sqrt (t/N)
  have hA₀ := zero_lt_one.trans_le hA
  have hX : X^2 = t^2/(N*y) := by
    unfold X
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have hY : Y^2 = t/N := Real.sq_sqrt (by positivity)
  change (X+Y)^2 ≤ _
  calc
    _ ≤ 2*X^2+2*Y^2 := by nlinarith only [sq_nonneg (X-Y)]
    _ = (2*t*(y+t))/(N*y) := by
      rw [hX,hY]
      field_simp [hN.ne',hy.ne']
      ring
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ (show 0 ≤ N*y by positivity)
      have hAy := mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg ht.le hy.le)
      calc
        2*t*(y+t) ≤ 4*A*t*y+2*t^2 := by nlinarith only [hAy,mul_nonneg ht.le hy.le]
        _ = _ := by field_simp [hA₀.ne']; ring

/-- The actual summed upper-strip phase error has two measured
mesoscopic coefficients and one polynomially rare contribution. -/
theorem exists_deformedShiftT2_phase_native_coefficients
    {A γ W C Cₐ B V₀ : ℝ} (hA : 1 ≤ A) (hγ : 0 < γ) (hW : 0 ≤ W)
    (hC : 0 ≤ C) (hV₀ : 0 ≤ V₀) :
    ∃ U₁ V₁ D₁ : ℝ, 0 ≤ U₁ ∧ 0 ≤ V₁ ∧ 0 ≤ D₁ ∧
      ∀ {N δ t q y s : ℝ}, 1 ≤ N → 0 ≤ δ → 0 < t → 0 < q → 1 ≤ N*q → 0 < y →
      let K := W*N^δ+2
      let L := y+t/(2*A)
      let F := deformedShiftSchurScale N t y
      let d := C*N^δ*F
      let α := Cₐ*(K+1)*F
      let V := V₀/(N*q)
      let U := U₁ * |s|^2 * N^δ/q
      let V' := V₁ * |s| * N^(2*δ)/Real.sqrt (N*q)
      let D := D₁ * |s|^2 * N^(-29:ℝ)
      (((N*4*A)/L)*(4*s^2*d*V+6*|s| * Real.sqrt V*α^2/L)+
        N*(s^2*(2/y)*N^(-32:ℝ)*(V+(4*N*B)^2)))/γ ≤
        deformedShiftT2PhaseHeightProfile N t A U V' D y := by
  let U₁ := 16*A*C*V₀/γ
  let V₁ := 96*A^2*Cₐ^2*(W+3)^2*Real.sqrt V₀/γ
  let D₁ := 2*(V₀+16*B^2)/γ
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨U₁,V₁,D₁,by unfold U₁; positivity,by unfold V₁; positivity,by unfold D₁; positivity,?_⟩
  intro N δ t q y s hN₁ hδ ht hq hNq hy K L F d α V U V' D
  have hN := zero_lt_one.trans_le hN₁
  have hL : 0 < L := by unfold L; positivity
  have hF : 0 ≤ F := by unfold F deformedShiftSchurScale; positivity
  have hK₀ : 0 ≤ K+1 := by unfold K; positivity
  have hK : K+1 ≤ (W+3)*N^δ := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_rpow hN₁ hδ) (by norm_num : (0:ℝ) ≤ 3)
    unfold K
    nlinarith only [h]
  have hKsq : (K+1)^2 ≤ (W+3)^2*N^(2*δ) := by
    refine (pow_le_pow_left₀ hK₀ hK 2).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hN.le]
    congr 2
    push_cast
    ring
  have hα : α^2 ≤ Cₐ^2*((W+3)^2*N^(2*δ))*(4*A*t*L/(N*y)) := by
    unfold α
    rw [mul_pow,mul_pow]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hKsq (sq_nonneg _)) ?_ (sq_nonneg _) (by positivity)
    exact sq_deformedShiftSchurScale_le_time_height hN ht hA hy
  have hRare : V+(4*N*B)^2 ≤ (V₀+16*B^2)*N^2 := by
    have hV : V ≤ V₀ := div_le_self hV₀ hNq
    have hN₂ : 1 ≤ N^2 := one_le_pow₀ hN₁
    exact (add_le_add (hV.trans (le_mul_of_one_le_right hV₀ hN₂))
      (show (4*N*B)^2 = 16*B^2*N^2 by ring).le).trans_eq (by ring)
  have hs : s^2 = |s|^2 := (sq_abs s).symm
  have hSqrt : Real.sqrt V = Real.sqrt V₀/Real.sqrt (N*q) := Real.sqrt_div hV₀ _
  have hScale : F/L = deformedShiftT2OuterHeightEnvelope N t A y := rfl
  let T₁ := ((N*4*A)/L)*(4*s^2*d*V)/γ
  let T₂ := ((N*4*A)/L)*(6*|s| * Real.sqrt V*α^2/L)/γ
  let T₃ := N*(s^2*(2/y)*N^(-32:ℝ)*(V+(4*N*B)^2))/γ
  have hT₁ : T₁ = U*deformedShiftT2OuterHeightEnvelope N t A y := by
    unfold T₁ U U₁ d V
    rw [← hScale,hs]
    field_simp [hN.ne',hq.ne',hL.ne',hγ.ne']
    ring
  have hT₂ : T₂ ≤ V'*(t/(y*L)) := calc
    _ ≤ ((N*4*A)/L)*(6*|s| * Real.sqrt V*(Cₐ^2*((W+3)^2*N^(2*δ))*(4*A*t*L/(N*y)))/L)/γ := by
      unfold T₂
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα (by positivity)) hL.le) (by positivity)) hγ.le
    _ = _ := by
      unfold V' V₁
      rw [hSqrt]
      field_simp [hN.ne',hy.ne',hL.ne',hγ.ne',(Real.sqrt_pos.2 (mul_pos hN hq)).ne']
      ring
  have hNpow : N*N^(-32:ℝ)*N^2 = N^(-29:ℝ) := by
    rw [show (N:ℝ)^2 = N^((2:ℕ):ℝ) from (Real.rpow_natCast _ _).symm]
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN,← Real.rpow_add hN]
    congr 1
    norm_num
  have hT₃ : T₃ ≤ D*y⁻¹ := calc
    _ ≤ N*(s^2*(2/y)*N^(-32:ℝ)*((V₀+16*B^2)*N^2))/γ := by
      unfold T₃
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRare (by positivity)) hN.le) hγ.le
    _ = (2*(V₀+16*B^2)/γ)*s^2*(N*N^(-32:ℝ)*N^2)*y⁻¹ := by ring
    _ = _ := by rw [hNpow,hs]
  calc
    _ = T₁+T₂+T₃ := by unfold T₁ T₂ T₃; ring
    _ ≤ _ := add_le_add (add_le_add hT₁.le hT₂) hT₃

end LevyProbe
