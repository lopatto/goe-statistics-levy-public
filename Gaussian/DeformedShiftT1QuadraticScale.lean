module

public import Gaussian.DeformedShiftT1QuadraticError

/-! The measured quadratic residual in T1 has its native two-height
Ward scale before summing the expected reciprocal cubes. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The exact native quadratic error simplifies to the reciprocal square
height scale on a sufficiently small exceptional event. -/
theorem deformedShift_T1_quadraticProfile_le
    {N a t K C p : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hp : p ≤ 1/N^2) :
    C*t^2*((K/(N*a))^2+(2/a)^2*p) +
      C*(2*t^2/N)*(4*K/(N*a^2)+(5/a^2)*p) ≤
      16*C*t^2*(K+1)^2/(N^2*a^2) := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hp1 : (2/a)^2*p ≤ 4/(N^2*a^2) := by
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq ?_
    field_simp
    norm_num
  have hp2 : (5/a^2)*p ≤ 5/(N*a^2) := by
    calc
      _ ≤ (5/a^2)*(1/N^2) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 5/(N^2*a^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right
          (by nlinarith only [hN,mul_nonneg hN'.le (sub_nonneg.2 hN)]) (sq_nonneg _))
  calc
    _ ≤ C*t^2*((K/(N*a))^2+4/(N^2*a^2))+
        C*(2*t^2/N)*(4*K/(N*a^2)+5/(N*a^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp1) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp2) (by positivity))
    _ = (C*t^2/(N^2*a^2))*(K^2+8*K+14) := by
      field_simp [hN'.ne',ha.ne']
      ring
    _ ≤ (C*t^2/(N^2*a^2))*(16*(K+1)^2) := mul_le_mul_of_nonneg_left
      (by nlinarith only [hK,sq_nonneg K]) (by positivity)
    _ = _ := by ring

/-- The actual ensemble-centered T1 quadratic Schur term under a
mean-zero minor tilt has the native finite-size bound. -/
theorem norm_integral_mul_sq_centered_deformedShiftSchurDenominator_le_native
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ w, ‖T w‖ ≤ C)
    (hCenter : (∫ w, T (zeroSites w {i}) ∂gaussianFrom u t) = 0)
    {K : ℝ} (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hProb : (gaussianFrom u t).real Gᶜ ≤ 1/(n : ℝ)^2)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z (z.im/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    ‖∫ w, T (zeroSites w {i})*(A w-(∫ v, A v ∂μ))^2 ∂μ‖ ≤
      16*C*t^2*(K+1)^2/((n : ℝ)^2*z.im^2) := by
  intro μ A
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC u)
  exact (norm_integral_mul_sq_centered_deformedShiftSchurDenominator_le
    u hu i ht hz T hT hC hCenter hK hG hLocal).trans
      (deformedShift_T1_quadraticProfile_le hN hz ht.le hK hC₀ hProb)

end LevyProbe
