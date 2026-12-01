module

public import Gaussian.DeformedShiftExpectedLoopStability
public import Gaussian.DeformedShiftResponseHigherScale
public import Gaussian.DeformedShiftCavityRadiusMean

/-! At the original clipped radius, the ensemble-mean derivative
response is bounded by the free response plus its Ward error. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The actual mean response has the same physical error scale as its
centered fixed moments on the native clipped disk. -/
theorem norm_one_add_integral_deformedShiftSchurTraceResponse_le_nativeRadius
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {K R b : ℝ} (hK : 0 ≤ K) (ha₁ : |z.im| ≤ 1)
    (hR : 0 < R) (hRη : R ≤ |z.im|/2)
    (hCavity : (2*K/((n : ℝ)*|z.im| * R))^2 ≤ 4/((n : ℝ)*|z.im|^3))
    (hResp : ‖1+(t : ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ b)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hProb : (gaussianFrom u t).real Gᶜ ≤ |z.im|/(n : ℝ))
    (hLocal : ∀ w ∈ G, ∀ v ∈ Metric.sphere z R,
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    ‖1+(∫ w, deformedShiftSchurTraceResponse w i z.re z.im ∂gaussianFrom u t)‖ ≤
      b+7*(t/(n : ℝ))*Real.sqrt ((n : ℝ)/|z.im|^3) := by
  let N := (n : ℝ)
  let a := |z.im|
  let B := Real.sqrt (N/a^3)
  let q := 2*K/(N*a*R)
  let p := (gaussianFrom u t).real Gᶜ
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have ha : 0 < a := abs_pos.mpr hz
  have hq : q ≤ 2*B/N := deformedShift_cavityRadius_error_le_ward hN ha
    (by unfold q; positivity) hCavity
  have hSmall : 1/a ≤ B := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    field_simp [ha.ne']
    exact ha₁.trans hN₁
  have hBad : (5/a^2)*p ≤ 5*B/N := by
    calc
      _ ≤ (5/a^2)*(a/N) := mul_le_mul_of_nonneg_left hProb (by positivity)
      _ = (5/N)*(1/a) := by field_simp [ha.ne',hN.ne']
      _ ≤ (5/N)*B := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = _ := by ring
  have hSquare := integral_norm_minorSquare_sub_freeDeriv_le_of_radius u i ht hz hK hR hRη hG hLocal
  have h := norm_one_add_integral_deformedShiftSchurTraceResponse_le_of_squareTrace_error u hu i ht hz hResp hSquare
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hq hBad) ht.le)).trans_eq ?_)
  change b+t*(2*B/N+5*B/N) = b+7*(t/N)*B
  ring

end LevyProbe
