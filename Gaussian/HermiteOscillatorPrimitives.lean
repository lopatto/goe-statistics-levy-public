module

public import Gaussian.HermiteNormalizedEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrals of the frequency factors in the Hermite bulk estimate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

private theorem continuous_hermiteOscillatorGap (n : ℕ) :
    Continuous (hermiteOscillatorGap n) := by
  unfold hermiteOscillatorGap
  fun_prop

private theorem hermiteOscillatorGap_pos_of_between {n : ℕ} {x y : ℝ}
    (hx : 0 < hermiteOscillatorGap n x) (hy : y ∈ Icc 0 x) :
    0 < hermiteOscillatorGap n y := by
  have h := pow_le_pow_left₀ hy.1 hy.2 2
  unfold hermiteOscillatorGap at hx ⊢
  linarith only [hx,h]

/-- Integrating the linear-over-gap term gives half the logarithm of the gap ratio. -/
theorem intervalIntegral_hermiteOscillatorGap_linear_div_le (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hGap : 1 ≤ hermiteOscillatorGap n x) :
    (∫ y in 0..x, y/hermiteOscillatorGap n y) ≤ Real.log (2*(n : ℝ)+1)/2 := by
  let q := hermiteOscillatorGap n
  have hqp (y : ℝ) (hy : y ∈ Icc 0 x) : 0 < q y :=
    hermiteOscillatorGap_pos_of_between (zero_lt_one.trans_le hGap) hy
  have hD (y : ℝ) (hy : y ∈ uIcc 0 x) :
      HasDerivAt (fun t => (-1/2 : ℝ)*Real.log (q t)) (y/q y) y := by
    rw [uIcc_of_le hx] at hy
    have hqD : HasDerivAt q (-2*y) y := by
      convert (hasDerivAt_const y (2*(n : ℝ)+1)).sub ((hasDerivAt_id y).pow 2) using 1
      · rfl
      · norm_num
    have h := (hqD.log (hqp y hy).ne').const_mul (-1/2)
    convert h using 1
    ring
  have hC : ContinuousOn (fun y => y/q y) (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    exact continuous_id.continuousOn.div (continuous_hermiteOscillatorGap n).continuousOn
      (fun y hy => (hqp y hy).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hC.intervalIntegrable]
  have hZero : q 0 = 2*(n : ℝ)+1 := by simp [q,hermiteOscillatorGap]
  rw [hZero]
  linarith only [Real.log_nonneg hGap]

/-- The reciprocal oscillator frequency has a bounded primitive up to
the turning point. -/
theorem intervalIntegral_inv_sqrt_hermiteOscillatorGap_le (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hGap : 0 < hermiteOscillatorGap n x) :
    (∫ y in 0..x, (Real.sqrt (hermiteOscillatorGap n y))⁻¹) ≤ Real.pi/2 := by
  let q := hermiteOscillatorGap n
  let A := Real.sqrt (2*(n : ℝ)+1)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hAs : A^2=2*(n : ℝ)+1 := Real.sq_sqrt (by positivity)
  have hMax : x < A := (sq_lt_sq₀ hx hA.le).1 (by
    rw [hAs]
    unfold hermiteOscillatorGap at hGap
    linarith only [hGap])
  have hs (y : ℝ) : A*Real.sqrt (1-(y/A)^2) = Real.sqrt (q y) := by
    have he : A^2*(1-(y/A)^2) = q y := by
      rw [mul_sub,mul_one,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hA.ne')]
      unfold q hermiteOscillatorGap
      rw [hAs]
    rw [← he,Real.sqrt_mul (sq_nonneg A),Real.sqrt_sq hA.le]
  have hD (y : ℝ) (hy : y ∈ uIcc 0 x) :
      HasDerivAt (fun t => Real.arcsin (t/A)) (Real.sqrt (q y))⁻¹ y := by
    rw [uIcc_of_le hx] at hy
    have hR : y/A < 1 := (div_lt_one hA).2 (hy.2.trans_lt hMax)
    have hR' : -1 < y/A := (by norm_num : (-1 : ℝ) < 0).trans_le (div_nonneg hy.1 hA.le)
    have h := (Real.hasDerivAt_arcsin hR'.ne' hR.ne).comp y ((hasDerivAt_id y).div_const A)
    convert h using 1
    · rfl
    · change (Real.sqrt (q y))⁻¹ = (1/Real.sqrt (1-(y/A)^2))*(1/A)
      rw [← hs, mul_inv]
      ring
  have hC : ContinuousOn (fun y => (Real.sqrt (q y))⁻¹) (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    exact ((Real.continuous_sqrt.comp (continuous_hermiteOscillatorGap n)).continuousOn).inv₀
      (fun y hy => (Real.sqrt_pos.2 (hermiteOscillatorGap_pos_of_between hGap hy)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hC.intervalIntegrable]
  simp only [zero_div,Real.arcsin_zero,sub_zero]
  exact Real.arcsin_le_pi_div_two _

/-- The frequency itself integrates to at most three times the dimension
between zero and an interior energy. -/
theorem intervalIntegral_sqrt_hermiteOscillatorGap_le {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : 0 ≤ x) (hGap : 0 ≤ hermiteOscillatorGap n x) :
    (∫ y in 0..x, Real.sqrt (hermiteOscillatorGap n y)) ≤ 3*(n : ℝ) := by
  let A := Real.sqrt (2*(n : ℝ)+1)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hs : A^2=2*(n : ℝ)+1 := Real.sq_sqrt (by positivity)
  have hX : x ≤ A := (sq_le_sq₀ hx hA).1 (by
    rw [hs]
    unfold hermiteOscillatorGap at hGap
    linarith only [hGap])
  have hN : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  calc
    _ ≤ ∫ _y in 0..x, A := by
      apply intervalIntegral.integral_mono_on hx
      · exact (Real.continuous_sqrt.comp (continuous_hermiteOscillatorGap n)).intervalIntegrable 0 x
      · exact continuous_const.intervalIntegrable 0 x
      · intro y _
        exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg y))
    _ = x*A := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    _ ≤ A^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hX hA
    _ ≤ _ := by linarith only [hs,hN]

end LevyProbe
