module

public import Gaussian.DeformedShiftHighTraceMoment
public import Gaussian.DeformedShiftTraceReflection
public import Gaussian.DeformedShiftDenominatorApproximation
import Gaussian.GOEConditioning
import Gaussian.GOEStart

/-! The signed Schur height chart has a uniform logarithmic mean-square
bound for the full trace and every actual deletion. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace LevyProbe

private theorem eventually_log_square_tail_le_nat_inv_cube :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)*4*Real.exp (-(Real.log n)^2) ≤ 1/(n : ℝ)^2 := by
  have hT : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_ge_atTop 5,eventually_ge_atTop (4:ℕ)] with n hLog hn
  have hN : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_four.trans_le hn)
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hProd : 0 ≤ Real.log n*(Real.log n-4) := mul_nonneg
    (by linarith only [hLog]) (by linarith only [hLog])
  have hExp : Real.exp (-(Real.log n)^2) ≤ ((n : ℝ)^4)⁻¹ := by
    calc
      _ ≤ Real.exp (-(4*Real.log n)) := Real.exp_le_exp.mpr
        (by nlinarith only [hProd])
      _ = _ := by
        rw [Real.exp_neg]
        change (Real.exp (((4 : ℕ) : ℝ)*Real.log n))⁻¹ = _
        rw [Real.exp_nat_mul,Real.exp_log hN]
  refine (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ (n : ℝ)*4)).trans ?_
  calc
    _ ≤ ((n : ℝ)*(n : ℝ))*((n : ℝ)^4)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hN.le) (by positivity)
    _ = _ := by field_simp [hN.ne']

private theorem integral_norm_sq_trace_sub_freeStieltjesComplex_le_upper_and_lower
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {h s L : ℝ} (hh : 0 < h) (hNh : 1 ≤ (n : ℝ)*h)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hst : s ≤ h) (hsA : s ≤ h^2/4) (hL : 1 ≤ L)
    {z : ℂ} (hz : h ≤ |z.im|) :
    let C := h⁻¹
    let K := 3*(2*C+2*C*(C+2*C+3+C)+(2*C)^2)
    let B := 200006*L^2/Real.sqrt n
    (∫ y, ‖traceResolvent y z.re z.im-deformedFreeStieltjesComplex u s z‖^2 ∂gaussianFrom u s) ≤
      8*K/((n : ℝ)*|z.im|)^2+32*B^4/|z.im|^6+
        (4/|z.im|^2)*((n : ℝ)*4*Real.exp (-L^2)) := by
  intro C K B
  have hNe := abs_pos.mp (hh.trans_le hz)
  rcases lt_or_gt_of_ne hNe with hNeg | hPos
  · rw [deformedFreeStieltjesComplex_of_im_neg u s hNeg,abs_of_neg hNeg]
    have hEq (y : UpperEntries n) :
        traceResolvent y z.re z.im = conj (traceResolvent y z.re (-z.im)) := by
      simpa only [neg_neg] using traceResolvent_reflect_height y z.re (-z.im)
    simp_rw [hEq,← map_sub,Complex.norm_conj]
    exact integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height hn u hu hh
      (by simpa only [abs_of_neg hNeg] using hz) hNh hs hs₁ hst hsA hL
  · rw [deformedFreeStieltjesComplex_of_im_nonneg u s hPos.le,abs_of_pos hPos]
    exact integral_norm_sq_trace_sub_freeStieltjes_le_of_large_height hn u hu hh
      (by simpa only [abs_of_pos hPos] using hz) hNh hs hs₁ hst hsA hL

/-- The same actual high-height law controls every cavity trace in both
half-planes, uniformly in energy with an eighth power of the logarithm. -/
theorem eventually_integral_norm_sq_minorTrace_sub_freeStieltjesComplex_le_of_large_height
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) (i : Fin n) (s : ℝ),
      0 < s → s ≤ min 1 (min h (h^2/4)) →
      ∀ z : ℂ, h ≤ |z.im| →
        (∫ y, ‖normalizedMinorResolventTrace y i z.re z.im-deformedFreeStieltjesComplex u s z‖^2
          ∂gaussianFrom u s) ≤ C*(Real.log n)^8/((n : ℝ)^2*|z.im|^2) := by
  let K₀ := h⁻¹
  let K := 3*(2*K₀+2*K₀*(K₀+2*K₀+3+K₀)+(2*K₀)^2)
  let V := 8*K+32*(200006:ℝ)^4/h^4+4
  let C := 2*V+8
  have hC : 0 < C := by unfold C V K K₀; positivity
  refine ⟨C,hC,?_⟩
  have hNFilter : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ)*h := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/h)] with n hn
    exact (div_le_iff₀ hh).1 hn
  have hLFilter : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hNFilter,hLFilter,eventually_log_square_tail_le_nat_inv_cube] with n hNh hL hTail
  intro u hu i s hs hsH z hz
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let a := |z.im|
  let L := Real.log n
  let m := deformedFreeStieltjesComplex u s z
  let T (y : UpperEntries n) := traceResolvent y z.re z.im
  let X (y : UpperEntries n) := normalizedMinorResolventTrace y i z.re z.im
  let B := 200006*L^2/Real.sqrt n
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha := hh.trans_le hz
  have hz₀ := abs_pos.mp ha
  have hL₈ : 1 ≤ L^8 := one_le_pow₀ hL
  have hBound := integral_norm_sq_trace_sub_freeStieltjesComplex_le_upper_and_lower hn u hu hh hNh hs
    (hsH.trans (min_le_left _ _)) ((le_min_iff.mp ((le_min_iff.mp hsH).2)).1)
    ((le_min_iff.mp ((le_min_iff.mp hsH).2)).2) hL hz
  dsimp only at hBound
  change (∫ y, ‖T y-m‖^2 ∂μ) ≤ 8*K/((n : ℝ)*a)^2+32*B^4/a^6+(4/a^2)*((n : ℝ)*4*Real.exp (-L^2)) at hBound
  have hBD : B^4 = (200006:ℝ)^4*L^8/(n : ℝ)^2 := by
    unfold B
    have hS : (Real.sqrt (n : ℝ))^4 = (n : ℝ)^2 := by
      rw [show (Real.sqrt (n : ℝ))^4 = ((Real.sqrt (n : ℝ))^2)^2 by ring,Real.sq_sqrt hN.le]
    rw [div_pow,mul_pow,← pow_mul,hS]
  have hT : (∫ y, ‖T y-m‖^2 ∂μ) ≤ V*L^8/((n : ℝ)^2*a^2) := by
    have hK : 0 ≤ K := by unfold K K₀; positivity
    have hA₁ : 8*K/((n : ℝ)*a)^2 ≤ (8*K)*L^8/((n : ℝ)^2*a^2) := by
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL₈) (by positivity)
    have hA₂ : 32*B^4/a^6 ≤ (32*(200006:ℝ)^4/h^4)*L^8/((n : ℝ)^2*a^2) := by
      rw [hBD]
      calc
        _ = (32*(200006:ℝ)^4*L^8/((n : ℝ)^2*a^2))/a^4 := by
          field_simp [hN.ne',ha.ne']
        _ ≤ (32*(200006:ℝ)^4*L^8/((n : ℝ)^2*a^2))/h^4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hh 4) (pow_le_pow_left₀ hh.le hz 4)
        _ = _ := by ring
    have hA₃ : (4/a^2)*((n : ℝ)*4*Real.exp (-L^2)) ≤ 4*L^8/((n : ℝ)^2*a^2) := by
      refine (mul_le_mul_of_nonneg_left hTail (by positivity)).trans ?_
      calc
        _ = 4/((n : ℝ)^2*a^2) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hL₈) (by positivity)
    exact hBound.trans ((add_le_add (add_le_add hA₁ hA₂) hA₃).trans_eq (by unfold V; ring))
  have hX (y : UpperEntries n) : ‖X y-m‖^2 ≤ 2*‖T y-m‖^2+2*(2/((n : ℝ)*a))^2 := by
    have hRank := norm_traceResolvent_sub_normalizedMinor_le_inv_abs_height y i z.re hz₀
    have h := norm_add_le (X y-T y) (T y-m)
    rw [sub_add_sub_cancel,norm_sub_rev (X y) (T y)] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add hRank le_rfl)) 2).trans ?_
    nlinarith only [sq_nonneg (‖T y-m‖-2/((n : ℝ)*a))]
  have hInt : Integrable (fun y => ‖T y-m‖^2) μ := by
    have hM := ((continuous_traceResolvent (n := n) z.re z.im hz₀).measurable.sub_const m).norm.pow_const 2
    refine (integrable_const ((2/a)^2)).mono' hM.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hm := norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u hs.le hz₀
    have hT (w : UpperEntries n) : ‖T w‖ ≤ a⁻¹ := by
      rcases lt_or_gt_of_ne hz₀ with h | h
      · have hE := traceResolvent_reflect_height w z.re (-z.im)
        rw [neg_neg] at hE
        rw [show a = -z.im by exact abs_of_neg h,show T w = traceResolvent w z.re z.im from rfl,hE,Complex.norm_conj]
        exact norm_traceResolvent_le_inv_height hn w z.re (-z.im) (neg_pos.mpr h)
      · rw [show a = z.im by exact abs_of_pos h]
        exact norm_traceResolvent_le_inv_height hn w z.re z.im h
    exact (norm_sub_le _ _).trans ((add_le_add (hT y) hm).trans_eq (by ring))
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hInt.const_mul 2).add (integrable_const _)) (ae_of_all _ hX)).trans ?_
  rw [integral_add' (hInt.const_mul 2) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]
  have hRank₂ : 2*(2/((n : ℝ)*a))^2 ≤ 8*L^8/((n : ℝ)^2*a^2) := by
    calc
      _ = 8/((n : ℝ)^2*a^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hL₈) (by positivity)
  change _ ≤ C*L^8/((n : ℝ)^2*a^2)
  exact (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num)) hRank₂).trans_eq (by unfold C; ring)

end LevyProbe
