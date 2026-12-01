module

public import Gaussian.DeformedShiftResponseHigherMoments
public import Gaussian.DeformedShiftNativeDerivativeBounds
public import Gaussian.ShiftCenteredPowerMoment
import Gaussian.GOEConditioning

/-! Absolute moments of the ensemble-centered derivative response follow
from the conditional quadratic row and the measured square-trace law. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The measured normalized square-trace approximation and Ward density
control every native moment of the ensemble-centered row response. -/
theorem integral_norm_pow_centered_deformedShiftSchurTraceResponse_le_native
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) {M K q : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hq : 0 ≤ q)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|))
    (hLocalSq : ∀ w ∈ G,
      ‖normalizedMinorResolventSquareTraceComplex w i z-deriv (deformedFreeStieltjesComplex u t) z‖ ≤ q) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let p := μ.real Gᶜ
    (∫ w, ‖B w-(∫ v, B v ∂μ)‖^k ∂μ) ≤ (2:ℝ)^(k-1)*
      (2*Real.exp 1*(k.factorial : ℝ)*(200000*(t/(n : ℝ)))^k*
        ((Real.sqrt ((n : ℝ)*(M+K/((n : ℝ)*a))/a^3))^k+
          (Real.sqrt ((n : ℝ)/a^4))^k*p)+
        t^k*((2*q+(5/a^2)*p)^k+(2/a^2)^k*p)) := by
  intro μ a B p
  let v (w : UpperEntries n) := normalizedMinorResolventSquareTraceComplex w i z
  let Q (w : UpperEntries n) := deformedShiftSchurTraceResponseCentered w i t z.re z.im
  let F := deriv (deformedFreeStieltjesComplex u t) z
  let X (w : UpperEntries n) := v w-(∫ v', v v' ∂μ)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have ha : 0 < a := abs_pos.mpr hz
  have hv : Measurable v := measurable_normalizedMinorResolventSquareTraceComplex i hz
  have hVcap (w : UpperEntries n) : ‖v w‖ ≤ 1/a^2 := by
    simpa only [inv_pow,one_div] using norm_normalizedMinorResolventSquareTraceComplex_le w i hz
  have hF : ‖F‖ ≤ 4/a^2 := norm_deriv_deformedFreeStieltjesComplex_le (Nat.zero_lt_of_lt i.isLt) u ht hz
  have hXm : Measurable X := hv.sub_const _
  have hXc (w : UpperEntries n) : ‖X w‖ ≤ 2/a^2 := by
    have h := norm_integral_le_of_norm_le (μ := μ) (f := v) (integrable_const (1/a^2)) (ae_of_all _ hVcap)
    rw [integral_const,probReal_univ,one_smul] at h
    exact (norm_sub_le _ _).trans ((add_le_add (hVcap w) h).trans_eq (by ring))
  have hXi : Integrable (fun w => ‖X w‖^k) μ :=
    (integrable_const ((2/a^2)^k)).mono' (hXm.norm.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hXc w) _)
  have hXbound : (∫ w, ‖X w‖^k ∂μ) ≤ (2*q+(5/a^2)*p)^k+(2/a^2)^k*p := by
    refine (integral_norm_pow_sub_mean_le_of_good_event hv F k hq hVcap hF hG hLocalSq).trans_eq ?_
    change (2*q+(1/a^2+4/a^2)*p)^k+(2*(1/a^2))^k*p = _
    rw [show 1/a^2+4/a^2=5/a^2 by ring,show 2*(1/a^2)=2/a^2 by ring]
  obtain ⟨hQ,hQbound⟩ := integral_norm_pow_deformedShiftSchurTraceResponseCentered_le_of_native
    u hu i ht.le hz hk hM hK hG hFree hLocal
  have hEq (w : UpperEntries n) : B w-(∫ v', B v' ∂μ) = Q w+(t : ℂ)*X w := by
    rw [show (∫ v', B v' ∂μ) = (t : ℂ)*(∫ v', v v' ∂μ) from
      integral_deformedShiftSchurTraceResponse_eq_minorSquareTrace u hu i ht.le hz]
    unfold Q X v B
    simp only [deformedShiftSchurTraceResponseCentered,normalizedMinorResolventSquareTraceComplex,
      Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  have hpw (w : UpperEntries n) : ‖B w-(∫ v', B v' ∂μ)‖^k ≤
      (2:ℝ)^(k-1)*(‖Q w‖^k+t^k*‖X w‖^k) := by
    rw [hEq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) k).trans ?_
    refine (add_pow_le (norm_nonneg (Q w)) (norm_nonneg ((t : ℂ)*X w)) k).trans_eq ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,mul_pow]
  have hBi := ((memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht.le hz hk).sub
    (memLp_const (∫ v', B v' ∂μ))).integrable_norm_pow'
  refine (integral_mono hBi (((hQ.integrable_norm_pow').add (hXi.const_mul _)).const_mul _)
    hpw).trans ?_
  rw [integral_const_mul,integral_add' hQ.integrable_norm_pow' (hXi.const_mul _),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hQbound
    (mul_le_mul_of_nonneg_left hXbound (by positivity))) (by positivity)

end LevyProbe
