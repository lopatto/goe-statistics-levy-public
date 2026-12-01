module

public import Gaussian.ClosedCharacteristic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Bounds for finite Stieltjes sums whose imaginary parts satisfy trace regularity. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

/-- `gijtgi`: the reciprocal square denominator as a function of the height. -/
def inverseSquareKernel (a t : ℝ) : ℝ := (a ^ 2 + t ^ 2)⁻¹

private theorem nonneg_inverseSquareKernel (a t : ℝ) : 0 ≤ inverseSquareKernel a t := by
  unfold inverseSquareKernel
  positivity

private theorem intervalIntegrable_inverseSquareKernel (a : ℝ) {v v' : ℝ}
    (hv : 0 < v) (hv' : v ≤ v') : IntervalIntegrable (inverseSquareKernel a) volume v v' := by
  apply ContinuousOn.intervalIntegrable_of_Icc hv'
  unfold inverseSquareKernel
  refine ((continuous_const.add (continuous_id.pow 2)).continuousOn.inv₀ fun t ht => ?_)
  have ht₀ : 0 < t := hv.trans_le ht.1
  exact (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos ht₀)).ne'

private theorem inversePole_norm_le_vertical (a : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖((a : ℂ) - (v : ℂ) * Complex.I)⁻¹‖ ≤ v⁻¹ := by
  have hi : ((a : ℂ) - (v : ℂ) * Complex.I).im = -v := by
    simp [Complex.sub_im, Complex.mul_im]
  have hn : v ≤ ‖(a : ℂ) - (v : ℂ) * Complex.I‖ := by
    simpa [hi, abs_of_pos hv] using
      Complex.abs_im_le_norm ((a : ℂ) - (v : ℂ) * Complex.I)
  rw [norm_inv]
  exact inv_le_inv₀ (hv.trans_le hn) hv |>.2 hn

private theorem inversePole_norm_le_horizontal {a v : ℝ} (ha : 0 < |a|) :
    ‖((a : ℂ) - (v : ℂ) * Complex.I)⁻¹‖ ≤ |a|⁻¹ := by
  have hr : ((a : ℂ) - (v : ℂ) * Complex.I).re = a := by
    simp [Complex.sub_re, Complex.mul_re]
  have hn : |a| ≤ ‖(a : ℂ) - (v : ℂ) * Complex.I‖ := by
    simpa only [hr] using Complex.abs_re_le_norm ((a : ℂ) - (v : ℂ) * Complex.I)
  rw [norm_inv]
  exact inv_le_inv₀ (ha.trans_le hn) ha |>.2 hn

/-- `gijtgi`: a one-pole estimate that integrates the height variable in place
of summing dyadic annuli. -/
theorem inversePole_norm_le_integral_kernel_to (a : ℝ) {v H : ℝ} (hv : 0 < v) (hvH : v ≤ H) :
    ‖((a : ℂ) - (v : ℂ) * Complex.I)⁻¹‖ ≤
      2 / H + 2 * (v / (a ^ 2 + v ^ 2)) + 5 * ∫ t in v..H, inverseSquareKernel a t := by
  have hH := hv.trans_le hvH
  have h2H : 0 ≤ 2 / H := by positivity
  have hI₀ : 0 ≤ ∫ t in v..H, inverseSquareKernel a t :=
    intervalIntegral.integral_nonneg_of_forall hvH (nonneg_inverseSquareKernel a)
  have hd : 0 < a ^ 2 + v ^ 2 := by positivity
  have hV : 0 ≤ v / (a ^ 2 + v ^ 2) := (div_pos hv hd).le
  by_cases ha : |a| ≤ v
  · have hsquare := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at hsquare
    have hmass : v⁻¹ ≤ 2 * (v / (a ^ 2 + v ^ 2)) := by
      rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ hv hd]
      nlinarith
    exact (inversePole_norm_le_vertical a hv).trans (hmass.trans (by linarith))
  · have ha₀ : 0 < |a| := hv.trans (lt_of_not_ge ha)
    by_cases ha₂ : H / 2 ≤ |a|
    · have hmass : |a|⁻¹ ≤ 2 / H := by
        rw [← one_div |a|, div_le_div_iff₀ ha₀ hH]
        linarith
      exact (inversePole_norm_le_horizontal (v := v) ha₀).trans (hmass.trans (by linarith))
    · let d := |a|
      have hd₀ : 0 < d := ha₀
      have hvd : v ≤ d := (lt_of_not_ge ha).le
      have hd₂ : 2 * d ≤ H := by dsimp [d]; linarith
      have hlep : d ≤ 2 * d := by linarith
      have hsub : (∫ t in d..2*d, inverseSquareKernel a t) ≤
          ∫ t in v..H, inverseSquareKernel a t :=
        intervalIntegral.integral_mono_interval hvd hlep hd₂
          (Filter.Eventually.of_forall (nonneg_inverseSquareKernel a))
          (intervalIntegrable_inverseSquareKernel a hv hvH)
      have hconst : (∫ _ : ℝ in d..2*d, (5 * d ^ 2)⁻¹) ≤
          ∫ t in d..2*d, inverseSquareKernel a t := by
        apply intervalIntegral.integral_mono_on hlep intervalIntegrable_const
          (intervalIntegrable_inverseSquareKernel a hd₀ hlep)
        intro t ht
        unfold inverseSquareKernel
        have hpos : 0 < a ^ 2 + t ^ 2 := by have := hd₀.trans_le ht.1; positivity
        apply (inv_le_inv₀ (show 0 < 5*d^2 by positivity) hpos).2
        have ht₁ := hd₀.trans_le ht.1
        have hsq := pow_le_pow_left₀ ht₁.le ht.2 2
        have hda : d^2 = a^2 := sq_abs a
        nlinarith
      have hdlen : (∫ _ : ℝ in d..2*d, (5 * d ^ 2)⁻¹) = d⁻¹ / 5 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hd₀.ne']
        ring
      have hint : d⁻¹ / 5 ≤ ∫ t in v..H, inverseSquareKernel a t := by
        rw [← hdlen]
        exact hconst.trans hsub
      exact (inversePole_norm_le_horizontal (v := v) ha₀).trans (by
        change d⁻¹ ≤ _
        linarith)

/-- `gijtgi`: the one-pole logarithmic estimate with upper height one. -/
theorem inversePole_norm_le_integral_kernel (a : ℝ) {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) :
    ‖((a : ℂ) - (v : ℂ) * Complex.I)⁻¹‖ ≤
      2 + 2 * (v / (a ^ 2 + v ^ 2)) + 5 * ∫ t in v..1, inverseSquareKernel a t := by
  simpa using inversePole_norm_le_integral_kernel_to a hv hv₁

/-- `mestimategijestimate`: the logarithmic control also holds for every
finite probability distribution of spectral weights, including unit vector overlaps. -/
theorem weighted_inversePole_norm_le_of_im_le {ι : Type*} [Fintype ι]
    (a β : ι → ℝ) (E A : ℝ) {v H : ℝ} (hv : 0 < v) (hvH : v ≤ H)
    (hβ : ∀ i, 0 ≤ β i) (hmass : ∑ i, β i = 1)
    (hreg : ∀ t ∈ Icc v H, ∑ i, β i * (t / ((a i - E)^2 + t^2)) ≤ A) :
    (∑ i, β i * ‖inversePole a ((E : ℂ) + (v : ℂ) * Complex.I) i‖) ≤
      2 / H + 2*A + 5*A*Real.log (H/v) := by
  let kernel (i : ι) (t : ℝ) := inverseSquareKernel (a i - E) t
  let M : ℝ → ℝ := ∑ i, fun t => β i * kernel i t
  let S (t : ℝ) := ∑ i, β i * (t / ((a i - E)^2 + t^2))
  have hS (t : ℝ) : S t = t * M t := by
    simp only [S, M, Finset.sum_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [kernel, inverseSquareKernel, div_eq_mul_inv]
    ring
  have hi (i : ι) : IntervalIntegrable (kernel i) volume v H :=
    intervalIntegrable_inverseSquareKernel (a i - E) hv hvH
  have hM : IntervalIntegrable M volume v H :=
    IntervalIntegrable.sum Finset.univ (fun i _ => (hi i).const_mul (β i))
  have hInt : (∫ t in v..H, M t) ≤ A * Real.log (H/v) := by
    rw [← integral_inv_of_pos hv (hv.trans_le hvH), ← intervalIntegral.integral_const_mul]
    have h_inv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume v H := by
      apply ContinuousOn.intervalIntegrable_of_Icc hvH
      exact continuousOn_id.inv₀ fun t ht => (hv.trans_le ht.1).ne'
    refine intervalIntegral.integral_mono_on hvH hM (h_inv.const_mul A) ?_
    intro t ht
    rw [← div_eq_mul_inv, le_div_iff₀ (hv.trans_le ht.1), mul_comm, ← hS]
    exact hreg t ht
  have hb (i : ι) : ‖inversePole a ((E : ℂ) + (v : ℂ) * Complex.I) i‖ ≤
      2 / H + 2 * (v * kernel i v) + 5 * ∫ t in v..H, kernel i t := by
    simpa [inversePole, kernel, inverseSquareKernel, Complex.ofReal_sub, sub_add_eq_sub_sub,
      div_eq_mul_inv] using inversePole_norm_le_integral_kernel_to (a i - E) hv hvH
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hβ i))
  have hconst : (∑ i, β i * (2 / H)) = 2 / H := by
    rw [← Finset.sum_mul, hmass, one_mul]
  have hweighted : (∑ i, β i * (2 * (v * kernel i v))) = 2 * S v := by
    rw [hS]
    simp only [M, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hint : (∑ i, β i * (5 * ∫ t in v..H, kernel i t)) = 5 * ∫ t in v..H, M t := by
    simp only [M, Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).const_mul (β i)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    ring
  simp only [mul_add, Finset.sum_add_distrib, hconst, hweighted, hint] at hs
  exact hs.trans (by linarith [hreg v ⟨le_rfl, hvH⟩])

/-- `gijtgi`: a regular upper bound on the imaginary Stieltjes transform gives a
logarithmic absolute resolvent bound, uniformly from the lower height to height one. -/
theorem average_inversePole_norm_le_of_im_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (E A : ℝ) {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1)
    (hreg : ∀ t ∈ Icc v 1, (stieltjesVector a ((E : ℂ) + (t : ℂ)*Complex.I)).im ≤ A) :
    (Fintype.card ι : ℝ)⁻¹ *
        (∑ i, ‖inversePole a ((E : ℂ) + (v : ℂ)*Complex.I) i‖) ≤
      2 + 2*A + 5*A*Real.log (1/v) := by
  let N := (Fintype.card ι : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let kernel (i : ι) (t : ℝ) := inverseSquareKernel (a i - E) t
  let M (t : ℝ) := N⁻¹ * ∑ i, kernel i t
  let S (t : ℝ) := (stieltjesVector a ((E : ℂ) + (t : ℂ) * Complex.I)).im
  have hS (t : ℝ) : S t = t * M t := by
    dsimp [S]
    rw [stieltjesVector_im]
    dsimp [M, kernel, inverseSquareKernel, N]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.mul_re, sub_zero, zero_sub, neg_mul_neg, div_eq_mul_inv]
    rw [← Finset.mul_sum]
    simp only [pow_two]
    ring
  have hintegrable (i : ι) : IntervalIntegrable (kernel i) volume v 1 :=
    intervalIntegrable_inverseSquareKernel (a i - E) hv hv₁
  have hM : IntervalIntegrable M volume v 1 := by
    simpa only [M, Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ (fun i _ => hintegrable i)).const_mul N⁻¹
  have hInt : (∫ t in v..1, M t) ≤ A * Real.log (1/v) := by
    rw [← integral_inv_of_pos hv zero_lt_one, ← intervalIntegral.integral_const_mul]
    have h_inv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume v 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc hv₁
      exact continuousOn_id.inv₀ fun t ht => (hv.trans_le ht.1).ne'
    refine intervalIntegral.integral_mono_on hv₁ hM (h_inv.const_mul A) ?_
    intro t ht
    have ht₀ := hv.trans_le ht.1
    rw [← div_eq_mul_inv, le_div_iff₀ ht₀, mul_comm, ← hS]
    exact hreg t ht
  have hsum (i : ι) : ‖inversePole a ((E : ℂ) + (v : ℂ)*Complex.I) i‖ ≤
      2 + 2 * (v * kernel i v) + 5 * ∫ t in v..1, kernel i t := by
    simpa [inversePole, kernel, inverseSquareKernel, Complex.ofReal_sub, sub_add_eq_sub_sub,
      div_eq_mul_inv] using inversePole_norm_le_integral_kernel (a i - E) hv hv₁
  have hsum_bound := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => hsum i)
    (inv_nonneg.mpr hN.le)
  have hrew : N⁻¹ * (∑ i, (2 + 2 * (v * kernel i v) + 5 * ∫ t in v..1, kernel i t)) =
      2 + 2 * S v + 5 * ∫ t in v..1, M t := by
    rw [hS]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hM_int :
        (∫ t in v..1, M t) = N⁻¹ * ∑ i, ∫ t in v..1, kernel i t := by
      dsimp only [M]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun i _ =>
        hintegrable i]
    rw [hM_int]
    rw [show (Fintype.card ι : ℝ) = N by rfl]
    dsimp only [M]
    field_simp [hN.ne']
  rw [hrew] at hsum_bound
  exact hsum_bound.trans (by linarith [hreg v ⟨le_rfl, hv₁⟩])

end LevyProbe
