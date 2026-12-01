module

public import Gaussian.DeformedShiftDenominatorMomentScale
public import Gaussian.DeformedShiftMinorTraceAbsoluteMoment
public import Gaussian.DeformedShiftDiagonalAbsoluteMoment
public import Gaussian.DeformedShiftDenominatorRowMoments

/-! The actual finite Schur moments retain both the row scale and the
diagonal-entry scale under the measured native local law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The real fluctuation scale of a Schur denominator. -/
def deformedShiftSchurScale (n t a : ℝ) : ℝ :=
  t/Real.sqrt (n*a)+Real.sqrt (t/n)

/-- Every positive integer moment of the actual centered Schur denominator
has its native Ward scale once the complementary probability is below
the stated polynomial threshold. -/
theorem integral_norm_pow_centered_deformedShiftSchurDenominator_le_native
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) {k : ℕ} (hk : 0 < k)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : |z.im| ≤ 1)
    (hNη : 1 ≤ (n : ℝ)*|z.im|)
    (hSize : K ≤ (n : ℝ)*|z.im|)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|))
    (hp₁ : (gaussianFrom u t).real Gᶜ ≤ |z.im|/(n : ℝ))
    (hpₖ : (gaussianFrom u t).real Gᶜ ≤ (|z.im|/(n : ℝ))^k) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let H := 2*Real.exp 1*(k.factorial : ℝ)*(200000:ℝ)^k
    let Gk := (Real.sqrt 2)^k*(∫ x : ℝ, |x|^k ∂gaussianReal 0 1)
    let C := (3:ℝ)^k*((2*K+2)^k+2^k+Gk+H*((Real.sqrt (M+1))^k+1))
    (∫ w, ‖A w-(∫ v, A v ∂μ)‖^k ∂μ) ≤ C*(deformedShiftSchurScale (n : ℝ) t a)^k := by
  intro μ a A H Gk C
  let X (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im-
    (∫ v, normalizedMinorResolventTrace v i z.re z.im ∂μ)
  let D (w : UpperEntries n) := gaussianDiagonalIncrement u w i
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
  let p := μ.real Gᶜ
  let q := K/((n : ℝ)*a)
  let w := Real.sqrt ((n : ℝ)*a)
  let s := t/w
  let d := Real.sqrt (t/(n : ℝ))
  let S := s+d
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr ((Nat.zero_lt_of_lt i.isLt).ne'))
  have ha : 0 < a := abs_pos.mpr hz
  have hw : 0 < w := Real.sqrt_pos.2 (mul_pos hN ha)
  have hw₁ : 1 ≤ w := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNη
  have hwa : w ≤ (n : ℝ)*a := by
    have h := Real.sq_sqrt (mul_nonneg hN.le ha.le)
    change w^2 = (n : ℝ)*a at h
    nlinarith only [h,mul_nonneg hw.le (sub_nonneg.2 hw₁)]
  have hwN : w ≤ (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hA.trans hN₁) hN.le)
    rwa [← pow_two,Real.sqrt_sq hN.le] at h
  have hs : 0 ≤ s := by unfold s; positivity
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hS₀ : 0 ≤ S := add_nonneg hs hd
  have hq : q ≤ 1 := (div_le_one (mul_pos hN ha)).2 hSize
  have hQw : q ≤ K/w := div_le_div_of_nonneg_left hK hw hwa
  have hPw : (2/a)*p ≤ 2/w := calc
    _ ≤ (2/a)*(a/(n : ℝ)) := mul_le_mul_of_nonneg_left hp₁ (by positivity)
    _ = 2/(n : ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hw hwN
  have hX₁ : 2*q+(2/a)*p ≤ (2*K+2)/w := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hQw (by norm_num)) hPw).trans_eq ?_
    ring
  have hX₂ : (2/a)^k*p ≤ (2/w)^k := calc
    _ ≤ (2/a)^k*(a/(n : ℝ))^k := mul_le_mul_of_nonneg_left hpₖ (by positivity)
    _ = (2/(n : ℝ))^k := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) hw hwN) k
  have hXm : t^k*(∫ v, ‖X v‖^k ∂μ) ≤ ((2*K+2)^k+2^k)*s^k := by
    have h := integral_norm_pow_centered_normalizedMinorResolventTrace_le_of_good
      u i ht hz k hK hG hLocal
    change (∫ v, ‖X v‖^k ∂μ) ≤ (2*K/((n : ℝ)*a)+(2/a)*p)^k+(2/a)^k*p at h
    have hC : 2*K/((n : ℝ)*a)+(2/a)*p = 2*q+(2/a)*p := by unfold q; ring
    rw [hC] at h
    refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add
      (pow_le_pow_left₀ (by unfold q p; positivity) hX₁ k) hX₂)) (by positivity)).trans_eq ?_
    unfold s
    simp only [div_pow]
    ring
  have hDm : (∫ v, |D v|^k ∂μ) = Gk*d^k := by
    rw [show (∫ v, |D v|^k ∂μ) =
      (Real.sqrt (2*t/(n : ℝ)))^k*(∫ x : ℝ, |x|^k ∂gaussianReal 0 1) from
      integral_abs_pow_gaussianDiagonalIncrement u ht i k]
    have h := Real.sqrt_mul (show 0 ≤ (2:ℝ) by norm_num) (t/(n : ℝ))
    rw [← mul_div_assoc] at h
    rw [h,mul_pow]
    unfold Gk d
    ring
  let V := Real.sqrt ((n : ℝ)/a)
  let V₁ := Real.sqrt ((n : ℝ)*(M+q)/a)
  let V₂ := Real.sqrt ((n : ℝ)/a^2)
  have hRV : t/(n : ℝ)*V = s := by
    unfold V s w
    rw [Real.sqrt_div hN.le,Real.sqrt_mul hN.le]
    have hN₂ := Real.sq_sqrt hN.le
    field_simp [hN.ne',ha.ne',ne_of_gt (Real.sqrt_pos.2 hN),ne_of_gt (Real.sqrt_pos.2 ha)]
    rw [hN₂]
  have hRV₁ : V₁ ≤ Real.sqrt (M+1)*V := by
    unfold V₁ V
    refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) hN.le) ha.le)).trans_eq ?_
    rw [← Real.sqrt_mul (show 0 ≤ M+1 by positivity)]
    congr 1
    ring
  have hRV₂ : V₂*(a/(n : ℝ)) ≤ V := by
    unfold V₂ V
    rw [Real.sqrt_div hN.le,Real.sqrt_sq ha.le,Real.sqrt_div hN.le]
    calc
      _ = Real.sqrt (n : ℝ)/(n : ℝ) := by field_simp
      _ ≤ Real.sqrt (n : ℝ) := div_le_self (Real.sqrt_nonneg _) hN₁
      _ ≤ _ := (le_div_iff₀ (Real.sqrt_pos.2 ha)).2
        (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA))
  have hQt := (integral_norm_pow_gaussianSchurFluctuation_le_of_nativeMinor
    u hu i ht hz hk hM hK hG hFree hLocal).2
  have hQm : (∫ v, ‖Q v‖^k ∂μ) ≤ H*((Real.sqrt (M+1))^k+1)*s^k := by
    calc
      _ ≤ H*((t/(n : ℝ)*V₁)^k+(t/(n : ℝ)*V₂)^k*p) := hQt.trans_eq (by
        unfold H V₁ V₂
        simp only [mul_pow]
        ring)
      _ ≤ H*((Real.sqrt (M+1)*s)^k+s^k) := by
        apply mul_le_mul_of_nonneg_left _ (by unfold H; positivity)
        apply add_le_add
        · apply pow_le_pow_left₀ (by unfold V₁; positivity)
          refine (mul_le_mul_of_nonneg_left hRV₁ (by positivity)).trans_eq ?_
          rw [← hRV]
          ring
        · calc
            _ ≤ (t/(n : ℝ)*V₂)^k*(a/(n : ℝ))^k := mul_le_mul_of_nonneg_left hpₖ (by unfold V₂; positivity)
            _ = (t/(n : ℝ)*(V₂*(a/(n : ℝ))))^k := by rw [← mul_pow,mul_assoc]
            _ ≤ (t/(n : ℝ)*V)^k := pow_le_pow_left₀ (by unfold V₂; positivity)
              (mul_le_mul_of_nonneg_left hRV₂ (by positivity)) k
            _ = _ := by rw [hRV]
      _ = _ := by rw [mul_pow]; ring
  have hGk₀ : 0 ≤ Gk := by
    unfold Gk
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)
  have hQ₀ : 0 ≤ H*((Real.sqrt (M+1))^k+1) := by unfold H; positivity
  have hScale : deformedShiftSchurScale (n : ℝ) t a = S := rfl
  have hmain := integral_norm_pow_centered_deformedShiftSchurDenominator_le_of_moments u hu i ht hz hk
  change _ ≤ (3:ℝ)^k*(t^k*(∫ v, ‖X v‖^k ∂μ)+(∫ v, |D v|^k ∂μ)+(∫ v, ‖Q v‖^k ∂μ)) at hmain
  refine hmain.trans ?_
  rw [hScale,hDm]
  have hs' : s^k ≤ S^k := pow_le_pow_left₀ hs (le_add_of_nonneg_right hd) _
  have hd' : d^k ≤ S^k := pow_le_pow_left₀ hd (le_add_of_nonneg_left hs) _
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (hXm.trans (mul_le_mul_of_nonneg_left hs' (by positivity)))
    (mul_le_mul_of_nonneg_left hd' hGk₀)) (hQm.trans (mul_le_mul_of_nonneg_left hs' hQ₀)))
      (by positivity)).trans_eq ?_
  unfold C
  ring

end LevyProbe
