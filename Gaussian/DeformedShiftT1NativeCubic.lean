module

public import Gaussian.DeformedShiftT1CubicActual
public import Gaussian.DeformedShiftSignedCubicBound
public import Gaussian.DeformedShiftT1SignedCubicScale
public import Gaussian.DeformedShiftNativeMomentCoefficient

/-! The actual signed cubic reciprocal error with its native fourth and
eighth Gaussian moments, retaining the expected reciprocal fourth power. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The fixed part of the kth native Schur moment constant. -/
def deformedShiftSchurMomentConstant (M : ℝ) (k : ℕ) : ℝ :=
  let H := 2*Real.exp 1*(k.factorial : ℝ)*(200000:ℝ)^k
  let Gk := (Real.sqrt 2)^k*(∫ x : ℝ, |x|^k ∂gaussianReal 0 1)
  (3:ℝ)^k*(2^k+2^k+Gk+H*((Real.sqrt (M+1))^k+1))

theorem deformedShiftSchurMomentConstant_pos {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    0 < deformedShiftSchurMomentConstant M k :=
  (deformedShiftSchur_momentCoefficient_le hM (le_refl (0:ℝ)) k).1

/-- The actual T1 cubic remainder uses a signed third moment, a measured
fourth moment and an eighth moment on the exceptional set. -/
theorem norm_integral_deformedShiftT1_cubicRemainder_le_native
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hTb : ∀ w, ‖T w‖ ≤ C)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : |z.im| ≤ 1)
    (hNη : 1 ≤ (n : ℝ)*|z.im|) (hSize : K ≤ (n : ℝ)*|z.im|)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|))
    (hProb : (gaussianFrom u t).real Gᶜ ≤ (|z.im|/(n : ℝ))^8)
    {S : Set (UpperEntries n)} (hS : MeasurableSet S) {L : ℝ} (hL : 0 < L)
    (hFloor : ∀ w ∈ S, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a₀ := ∫ w, A w ∂μ
    let D (w : UpperEntries n) := A w-a₀
    let W (w : UpperEntries n) := T (zeroSites w {i})
    let F := (K+1)*deformedShiftSchurScale (n : ℝ) t a
    a₀ ≠ 0 →
    ‖∫ w, W w*(D w^3/(a₀^3*A w)) ∂μ‖ ≤
      (32*C*(K+1)^3*(M+2)*(t^3/((n : ℝ)^2*a^2)+t^2/((n : ℝ)^2*a))+
        (C/L)*(deformedShiftSchurMomentConstant M 4)*F^4+
        (C/a)*((Real.sqrt (deformedShiftSchurMomentConstant M 8))*F^4*Real.sqrt (μ.real Sᶜ)))/‖a₀‖^4 := by
  intro μ a A a₀ D W F ha₀
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hN₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hN
  have ha : 0 < a := abs_pos.mpr hz.ne'
  have hC : 0 ≤ C := (norm_nonneg _).trans (hTb u)
  let p := μ.real Gᶜ
  have hp₀ : 0 ≤ p := measureReal_nonneg
  have haN : a/(n : ℝ) ≤ 1 := (div_le_one hN₀).2 (hA.trans hN)
  have hp (k : ℕ) (hk : k ≤ 8) : p ≤ (a/(n : ℝ))^k :=
    hProb.trans (pow_le_pow_of_le_one (by positivity) haN hk)
  have hp₁ : p ≤ a/(n : ℝ) := by simpa only [pow_one] using hp 1 (by decide)
  have hp₂ : p ≤ a/(n : ℝ)^2 :=
    (hp 2 (by decide)).trans (by
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [pow_two]
      exact mul_le_of_le_one_right ha.le hA)
  have hCubic := (norm_integral_mul_cube_centered_deformedShiftSchurDenominator_le
    u hu i ht.le hz T hT hC hTb hM hK hFree hG hLocal).trans
      (deformedShift_signedCubicProfile_le hN ht.le ha hA hNη hp₀ hp₂ hK hSize hM hC)
  have hF : 0 ≤ F := by unfold F deformedShiftSchurScale; positivity
  have hMoment (k : ℕ) (hk : 0 < k) (hk₈ : k ≤ 8) :
      (∫ w, ‖D w‖^k ∂μ) ≤ deformedShiftSchurMomentConstant M k*F^k := by
    have h := integral_norm_pow_centered_deformedShiftSchurDenominator_le_native
      u hu i ht.le hz.ne' hk hM hK hA hNη hSize hFree hG hLocal hp₁ (hp k hk₈)
    have hC' := (deformedShiftSchur_momentCoefficient_le hM hK k).2
    refine h.trans ((mul_le_mul_of_nonneg_right hC' (by unfold deformedShiftSchurScale; positivity)).trans_eq ?_)
    unfold deformedShiftSchurMomentConstant F
    rw [mul_pow,mul_assoc]
  have hFour := hMoment 4 (by decide) (by decide)
  have hEight := hMoment 8 (by decide) (by decide)
  have hE : Real.sqrt (∫ w, ‖D w‖^8 ∂μ) ≤ (Real.sqrt (deformedShiftSchurMomentConstant M 8))*F^4 := by
    refine (Real.sqrt_le_sqrt hEight).trans_eq ?_
    rw [Real.sqrt_mul (deformedShiftSchurMomentConstant_pos hM 8).le,
      show (8:ℕ) = 4*2 by norm_num,pow_mul,Real.sqrt_sq (pow_nonneg hF _)]
  have h := norm_integral_deformedShiftT1_cubicRemainder_le_of_measured_floor
    u hu i ht.le hz.ne' T hT hC hTb hS hL hFloor ha₀
  have hFour' := mul_le_mul_of_nonneg_left hFour (show 0 ≤ C/L by positivity)
  rw [← mul_assoc] at hFour'
  exact h.trans (div_le_div_of_nonneg_right (add_le_add (add_le_add hCubic hFour')
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)) (by positivity))) (by positivity))

end LevyProbe
