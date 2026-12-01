module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The smooth plateau cutoff in the weighted finite-speed argument of LSY v4, §4.1. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

private theorem smoothTransition_reflection (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have hx : 1 - (1 - x) = x := by ring
  have hden := (Real.smoothTransition.pos_denom x).ne'
  unfold Real.smoothTransition
  rw [hx, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  exact (add_div _ _ _).symm.trans (div_self hden)

private theorem integral_smoothTransition_zero_one :
    (∫ x in (0 : ℝ)..1, Real.smoothTransition x) = 1 / 2 := by
  have hSub : (∫ x in (0 : ℝ)..1, Real.smoothTransition (1 - x)) =
      ∫ x in (0 : ℝ)..1, Real.smoothTransition x := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) Real.smoothTransition 1)
  have hRefl : (∫ x in (0 : ℝ)..1, Real.smoothTransition x + Real.smoothTransition (1 - x)) = 1 := by
    simp only [smoothTransition_reflection, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hV : Continuous (fun x : ℝ => Real.smoothTransition (1 - x)) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (Real.smoothTransition.continuous.intervalIntegrable 0 1)
    (hV.intervalIntegrable 0 1), hSub] at hRefl
  linarith

private theorem exists_deriv_smoothTransition_bound :
    ∃ C ≥ 0, ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hDeriv : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hDeriv.continuousOn
  refine ⟨max C 0, le_max_right .., fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (by simpa only [Real.norm_eq_abs] using hC x hx : |deriv Real.smoothTransition x| ≤ C).trans
      (le_max_left ..)
  have hOutside : x < 0 ∨ 1 < x := not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from hx) |>.imp
    lt_of_not_ge lt_of_not_ge
  have hZero : deriv Real.smoothTransition x = 0 := by
    rcases hOutside with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt (show y < 0 from hy))
      simpa only [deriv_const] using he.deriv_eq
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt (show 1 < y from hy))
      simpa only [deriv_const] using he.deriv_eq
  simpa only [hZero, abs_zero] using le_max_right C 0

/-- `universalityperturbation2`: the smooth decreasing cutoff is negative identity
on `[-a,a]`, then changes to a constant on each side over a width `d`. Its plateaus
are exactly `±(a+d/2)` and its first two derivatives have the required uniform bounds. -/
theorem exists_shortRange_smoothCutoff :
    ∃ C ≥ 0, ∀ {a d : ℝ}, 0 ≤ a → 0 < d → ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (-x) = -ψ x) ∧
      (∀ x, |x| ≤ a → ψ x = -x) ∧
      (∀ x, a + d ≤ x → ψ x = -(a + d/2)) ∧
      (∀ x, -deriv ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, |deriv (deriv ψ) x| ≤ C / d) := by
  obtain ⟨M, hM, hMd⟩ := exists_deriv_smoothTransition_bound
  refine ⟨2*M, by positivity, fun {a d} ha hd => ?_⟩
  let u (x : ℝ) := (x - a) / d
  let ℓ (x : ℝ) := (-x - a) / d
  let g (x : ℝ) := 1 - Real.smoothTransition (u x) - Real.smoothTransition (ℓ x)
  let ψ (x : ℝ) := -(∫ t in 0..x, g t)
  have hu : ContDiff ℝ ∞ u := (contDiff_id.sub contDiff_const).div_const _
  have hℓ : ContDiff ℝ ∞ ℓ := (contDiff_id.neg.sub contDiff_const).div_const _
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub (Real.smoothTransition.contDiff.comp hu)).sub
    (Real.smoothTransition.contDiff.comp hℓ)
  have hgC : Continuous g := hg.continuous
  have ψD (x : ℝ) : HasDerivAt ψ (-g x) x := (intervalIntegral.integral_hasDerivAt_right
    (hgC.intervalIntegrable 0 x) hgC.stronglyMeasurable.stronglyMeasurableAtFilter hgC.continuousAt).neg
  have hDeriv : deriv ψ = fun x => -g x := funext fun x => (ψD x).deriv
  have hψ : ContDiff ℝ ∞ ψ := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (ψD x).differentiableAt, hDeriv.symm ▸ hg.neg⟩
  have hEven (x : ℝ) : g (-x) = g x := by
    dsimp [g, u, ℓ]
    rw [neg_neg]
    ring
  have hAt (x : ℝ) (hx : |x| ≤ a) : g x = 1 := by
    have hu' : u x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp hx).2) hd.le
    have hℓ' : ℓ x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (show -x - a ≤ 0 by linarith [(abs_le.mp hx).1]) hd.le
    simp [g, Real.smoothTransition.zero_of_nonpos hu', Real.smoothTransition.zero_of_nonpos hℓ']
  have hPos (x : ℝ) (hx : 0 ≤ x) : g x = 1 - Real.smoothTransition (u x) := by
    have hℓ' : ℓ x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (show -x - a ≤ 0 by linarith) hd.le
    simp [g, Real.smoothTransition.zero_of_nonpos hℓ']
  have hZero (x : ℝ) (hx : a+d ≤ x) : g x = 0 := by
    have hu' : 1 ≤ u x := (le_div_iff₀ hd).2 (show 1 * d ≤ x - a by linarith)
    rw [hPos x (by linarith), Real.smoothTransition.one_of_one_le hu', sub_self]
  have hOdd (x : ℝ) : ψ (-x) = -ψ x := by
    change -(∫ t in 0..(-x), g t) = - -(∫ t in 0..x, g t)
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) g
    have hSwap : (∫ t in (0 : ℝ)..x, g t) = ∫ t in -x..0, g t := by
      simpa only [hEven, neg_zero] using h
    rw [hSwap, ← intervalIntegral.integral_symm, neg_neg]
  have hCore (x : ℝ) (hx : |x| ≤ a) : ψ x = -x := by
    have hEq : (∫ t in 0..x, g t) = ∫ _ in 0..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply hAt
      rw [abs_le] at hx ⊢
      exact ⟨(le_min (by linarith) hx.1).trans ht.1, ht.2.trans (max_le ha hx.2)⟩
    simp only [ψ, hEq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hUpper (x : ℝ) (hx : a+d ≤ x) : ψ x = -(a+d/2) := by
    have hInt₀ : (∫ t in 0..a, g t) = a := neg_injective (hCore a (le_of_eq (abs_of_nonneg ha)))
    have hInt₂ : (∫ t in a+d..x, g t) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx]
      exact fun t ht => hZero t ht.1
    have hR : (∫ t in a..a+d, Real.smoothTransition (u t)) = d / 2 := by
      have hTrans := intervalIntegral.integral_comp_sub_right (a := a) (b := a+d)
        (fun t => Real.smoothTransition (t/d)) a
      rw [sub_self, add_sub_cancel_left] at hTrans
      have hDil := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := d)
        Real.smoothTransition hd.ne'
      rw [zero_div, div_self hd.ne', integral_smoothTransition_zero_one, smul_eq_mul] at hDil
      exact (hTrans.trans hDil).trans (by ring)
    have hInt₁ : (∫ t in a..a+d, g t) = d / 2 := by
      calc
        _ = ∫ t in a..a+d, (1 : ℝ) - Real.smoothTransition (u t) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le (by linarith : a ≤ a+d)]
          exact fun t ht => hPos t (ha.trans ht.1)
        _ = _ := by
          have hV : Continuous (fun t => Real.smoothTransition (u t)) :=
            Real.smoothTransition.continuous.comp hu.continuous
          rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)))
            (hV.intervalIntegrable a (a+d)), hR, intervalIntegral.integral_const,
            add_sub_cancel_left, smul_eq_mul, mul_one]
          ring
    change -(∫ t in 0..x, g t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgC.intervalIntegrable 0 (a+d))
        (hgC.intervalIntegrable (a+d) x),
      ← intervalIntegral.integral_add_adjacent_intervals (hgC.intervalIntegrable 0 a)
        (hgC.intervalIntegrable a (a+d)), hInt₀, hInt₁, hInt₂, add_zero]
  refine ⟨ψ, hψ, hOdd, hCore, hUpper, ?_, ?_⟩
  · intro x
    rw [hDeriv, neg_neg]
    have hp (y : ℝ) (hy : 0 ≤ y) : g y ∈ Icc (0 : ℝ) 1 := by
      rw [hPos y hy]
      exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    rcases le_total 0 x with hx | hx
    · exact hp x hx
    · rw [← hEven x]
      exact hp (-x) (by linarith)
  · intro x
    rw [hDeriv]
    have hdρ (y : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
    have huD : HasDerivAt u (1/d) x := ((hasDerivAt_id x).sub_const a).div_const d
    have hℓD : HasDerivAt ℓ ((-1)/d) x := (((hasDerivAt_id x).neg).sub_const a).div_const d
    have hgd : HasDerivAt g
        (0 - deriv Real.smoothTransition (u x) * (1/d) - deriv Real.smoothTransition (ℓ x) * ((-1)/d)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hdρ (u x)).comp x huD)).sub ((hdρ (ℓ x)).comp x hℓD)
    change |deriv (-g) x| ≤ 2 * M / d
    rw [hgd.neg.deriv, abs_neg, zero_sub]
    calc
      _ ≤ |-deriv Real.smoothTransition (u x) * (1/d)| +
          |deriv Real.smoothTransition (ℓ x) * ((-1)/d)| := by
        rw [neg_mul]
        exact abs_sub _ _
      _ ≤ M * (1/d) + M * (1/d) := by
        simp only [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hd]
        exact add_le_add (mul_le_mul_of_nonneg_right (hMd _) (by positivity))
          (mul_le_mul_of_nonneg_right (hMd _) (by positivity))
      _ = _ := by ring

end LevyProbe
