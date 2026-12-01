module

public import Gaussian.DeformedShiftHighTraceMoment
public import Gaussian.DeformedShiftHighTraceSmallTimeThreshold
public import Gaussian.DeformedShiftTraceReflection
import Gaussian.GOEConditioning

/-! The original high-height Schur argument retains a factor of the
Gaussian time throughout its signed averaged trace bound. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

/-- Keeping the full high subordination height in the Schur coefficient
and its square-root-time row threshold gives a sharp time factor. -/
theorem integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height_smallTime
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {h t E a L : ℝ} (hh : 0 < h) (ha : h ≤ a) (hNh : 1 ≤ (n : ℝ)*h)
    (ht : 0 < t) (ht₁ : t ≤ 1) (htA : t ≤ h^2/4) (hL : 1 ≤ L) :
    let C := h⁻¹
    let K := 3*(2*C/h+2*C*(C+2*C+3+C)/h^2+(2*C/h)^2)
    let B := 200006*L^2*Real.sqrt t/Real.sqrt n
    (∫ w, ‖traceResolvent w E a-freeStieltjes u t E a‖^2 ∂gaussianFrom u t) ≤
      8*K*t/((n : ℝ)*a)^2+32*B^4/a^6+4/a^2*((n : ℝ)*4*Real.exp (-L^2)) := by
  intro C K B
  let c := h/t
  let U := 2*C/h
  let V := 2*C*(C+2*C+3+C)/h^2+(2*C/h)^2
  have hc : 0 < c := by unfold c; positivity
  have hct : c*t ≤ h := (div_mul_cancel₀ h ht.ne').le
  have hta : Real.sqrt t ≤ a := by
    refine (Real.sqrt_le_iff.2 ⟨hh.le,?_⟩).trans ha
    linarith only [htA,sq_nonneg h]
  have h := integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height_threshold
    hn u hu (E := E) hh ha hNh ht htA hL (B := B) hc hct (by unfold B; positivity)
    (fun w i => deformedDiagonalSchurThreshold_le_sqrt_time_of_large_height w i ht.le
      (hh.trans_le ha) hta hL)
  dsimp only at h
  refine h.trans ?_
  have hCoef : 3*(2*C/c+2*C*(C+2*C+3+C)/c^2+(2*C/c)^2) ≤ K*t := by
    have hEq : 3*(2*C/c+2*C*(C+2*C+3+C)/c^2+(2*C/c)^2) = 3*(U*t+V*t^2) := by
      unfold c U V
      field_simp [hh.ne',ht.ne'] <;> ring
    have hV : 0 ≤ V := by unfold V C; positivity
    rw [hEq]
    have ht₂ : t^2 ≤ t := by rw [pow_two]; exact mul_le_of_le_one_right ht.le ht₁
    calc
      _ ≤ 3*(U*t+V*t) := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht₂ hV)) (by norm_num)
      _ = _ := by unfold U V K; ring
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCoef (by norm_num : (0:ℝ) ≤ 8))
    (by positivity)) le_rfl) le_rfl

private theorem eventually_log_square_tail_le_nat_inv_cube_smallTime :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)*4*Real.exp (-(Real.log n)^2) ≤ 1/(n : ℝ)^3 := by
  have hT : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_ge_atTop 5,eventually_ge_atTop (4:ℕ)] with n hLog hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_four.trans_le hn)
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hProd : 0 ≤ Real.log n*(Real.log n-5) := mul_nonneg
    (by linarith only [hLog]) (by linarith only [hLog])
  have hExp : Real.exp (-(Real.log n)^2) ≤ ((n : ℝ)^5)⁻¹ := by
    calc
      _ ≤ Real.exp (-(5*Real.log n)) := Real.exp_le_exp.mpr (by nlinarith only [hProd])
      _ = _ := by
        rw [Real.exp_neg]
        change (Real.exp (((5 : ℕ) : ℝ)*Real.log n))⁻¹ = _
        rw [Real.exp_nat_mul,Real.exp_log hN]
  refine (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ (n : ℝ)*4)).trans ?_
  calc
    _ ≤ ((n : ℝ)*(n : ℝ))*((n : ℝ)^5)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hN.le) (by positivity)
    _ = _ := by field_simp [hN.ne']

/-- The actual normalized high trace has a log-weighted t/N² variance
about its free reference uniformly in every real energy and both signs. -/
theorem eventually_integral_norm_sq_trace_sub_freeStieltjesComplex_le_large_height_smallTime
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) (t : ℝ),
      (n : ℝ)⁻¹ ≤ t → t ≤ min 1 (h^2/4) →
      ∀ z : ℂ, h ≤ |z.im| →
        (∫ w, ‖traceResolvent w z.re z.im-deformedFreeStieltjesComplex u t z‖^2 ∂gaussianFrom u t) ≤
          C*t*(Real.log n)^8/((n : ℝ)^2*|z.im|^2) := by
  let A := h⁻¹
  let K := 3*(2*A/h+2*A*(A+2*A+3+A)/h^2+(2*A/h)^2)
  let C := 8*K+32*(200006:ℝ)^4/h^4+4
  have hK : 0 ≤ K := by unfold K A; positivity
  have hC : 0 < C := by unfold C; positivity
  have hNinf := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLinf : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hNinf
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hNinf.eventually_ge_atTop (1/h),hLinf.eventually_ge_atTop 1,
    eventually_log_square_tail_le_nat_inv_cube_smallTime] with n hn hNh hLog hTail
  intro u hu t htLo htHi z hz
  let N := (n : ℝ)
  let L := Real.log n
  let B := 200006*L^2*Real.sqrt t/Real.sqrt n
  let a := |z.im|
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have ht : 0 < t := (inv_pos.mpr hN).trans_le htLo
  have ht₁ : t ≤ 1 := htHi.trans (min_le_left _ _)
  have htA : t ≤ h^2/4 := htHi.trans (min_le_right _ _)
  have ha := hh.trans_le hz
  have hz₀ := abs_pos.mp ha
  have hOne : 1 ≤ N*h := (div_le_iff₀ hh).1 hNh
  have hPos (E y : ℝ) (hy : h ≤ y) :
      (∫ w, ‖traceResolvent w E y-freeStieltjes u t E y‖^2 ∂gaussianFrom u t) ≤
        8*K*t/(N*y)^2+32*B^4/y^6+4/y^2*(N*4*Real.exp (-L^2)) :=
    integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height_smallTime hn u hu hh hy hOne ht ht₁ htA hLog
  have hH : (∫ w, ‖traceResolvent w z.re z.im-deformedFreeStieltjesComplex u t z‖^2 ∂gaussianFrom u t) ≤
      8*K*t/(N*a)^2+32*B^4/a^6+4/a^2*(N*4*Real.exp (-L^2)) := by
    rcases lt_or_gt_of_ne hz₀ with hnz | hpz
    · rw [deformedFreeStieltjesComplex_of_im_neg u t hnz]
      have hR (w : UpperEntries n) : traceResolvent w z.re z.im =
          conj (traceResolvent w z.re (-z.im)) := by
        simpa only [neg_neg] using traceResolvent_reflect_height w z.re (-z.im)
      simp_rw [hR,← map_sub,Complex.norm_conj]
      simpa only [a,abs_of_neg hnz] using hPos z.re (-z.im) (by simpa only [abs_of_neg hnz] using hz)
    · rw [deformedFreeStieltjesComplex_of_im_nonneg u t hpz.le]
      simpa only [a,abs_of_pos hpz] using hPos z.re z.im (by simpa only [abs_of_pos hpz] using hz)
  have hL₈ : 1 ≤ L^8 := one_le_pow₀ hLog
  have hB₄ : B^4 = (200006:ℝ)^4*L^8*t^2/N^2 := by
    unfold B
    rw [div_pow,mul_pow,mul_pow,← pow_mul,
      show (Real.sqrt t)^4 = ((Real.sqrt t)^2)^2 by ring,Real.sq_sqrt ht.le,
      show (Real.sqrt N)^4 = ((Real.sqrt N)^2)^2 by ring,Real.sq_sqrt hN.le]
  have h₁ : 8*K*t/(N*a)^2 ≤ 8*K*t*L^8/(N^2*a^2) := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL₈) (by positivity)
  have h₂ : 32*B^4/a^6 ≤ 32*(200006:ℝ)^4/h^4*t*L^8/(N^2*a^2) := by
    rw [hB₄]
    have hExp : a^6 = a^4*a^2 := by ring
    have ht₂ : t^2 ≤ t := by
      rw [pow_two]
      exact mul_le_of_le_one_right ht.le ht₁
    rw [hExp]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht₂ (by positivity)) (by positivity))
      (by norm_num)) (by positivity)).trans ?_
    calc
      _ = (32*(200006:ℝ)^4*t*L^8/(N^2*a^2))/a^4 := by ring
      _ ≤ (32*(200006:ℝ)^4*t*L^8/(N^2*a^2))/h^4 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hh _) (pow_le_pow_left₀ hh.le hz _)
      _ = _ := by ring
  have h₃ : 4/a^2*(N*4*Real.exp (-L^2)) ≤ 4*t*L^8/(N^2*a^2) := by
    have hSmall : 1/N^3 ≤ t/N^2 := by
      rw [show 1/N^3 = N⁻¹/N^2 by ring]
      exact div_le_div_of_nonneg_right htLo (by positivity)
    calc
      _ ≤ 4/a^2*(t/N^2) := mul_le_mul_of_nonneg_left (hTail.trans hSmall) (by positivity)
      _ = 4*t/(N^2*a^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL₈) (by positivity)
  exact hH.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold C; ring))

end LevyProbe
