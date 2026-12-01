module

public import Gaussian.DeformedShiftTraceReflection
public import Gaussian.DeformedShiftFreeStieltjes
public import Gaussian.ShiftCenteredSecondMoment
public import Gaussian.GOEStart
import Gaussian.GOEConditioning
import Local.BulkSpectralVariation

/-! The normalized full trace and the actual two deletion variances give
exactly the two terms used by the T1 site-and-trace replacement. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace LevyProbe

/-- The L² norm of the centered full normalized trace follows from the
same good event used for one cavity. -/
theorem sqrt_integral_norm_sq_centered_traceResolvent_le_native
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z.im ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hProb : (gaussianFrom u t).real Gᶜ ≤ 1/(n : ℝ)^2)
    (hLocal : ∀ w ∈ G,
      ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let m (w : UpperEntries n) := traceResolvent w z.re z.im
    Real.sqrt (∫ w, ‖m w-(∫ v, m v ∂μ)‖^2 ∂μ) ≤ (K+4)/((n : ℝ)*|z.im|) := by
  intro μ m
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let a := |z.im|
  let N := (n : ℝ)
  let f := deformedFreeStieltjesComplex u t z
  have hNnat : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < N := Nat.cast_pos.mpr hNnat
  have ha : 0 < a := abs_pos.mpr hz
  have hC (w : UpperEntries n) : ‖m w‖ ≤ 1/a := by
    rcases lt_or_gt_of_ne hz with h | h
    · have hw := norm_traceResolvent_le_inv_height hNnat w z.re (-z.im) (neg_pos.mpr h)
      simpa only [m,a,abs_of_neg h,traceResolvent_reflect_height,Complex.norm_conj,one_div] using hw
    · simpa only [m,a,abs_of_pos h,one_div] using norm_traceResolvent_le_inv_height hNnat w z.re z.im h
  have hF : ‖f‖ ≤ 1/a := by
    simpa only [one_div] using norm_deformedFreeStieltjesComplex_le_inv_abs_height hNnat u ht hz
  have hGood (w : UpperEntries n) (hw : w ∈ G) : ‖m w-f‖ ≤ (K+2)/(N*a) := by
    refine ((norm_sub_le_norm_sub_add_norm_sub (m w) (normalizedMinorResolventTrace w i z.re z.im) f).trans
      (add_le_add (norm_traceResolvent_sub_normalizedMinor_le_inv_abs_height w i z.re hz)
        (hLocal w hw))).trans_eq ?_
    rw [← add_div,add_comm (2:ℝ)]
  have hGlobal (w : UpperEntries n) : ‖m w-f‖ ≤ 2/a :=
    ((norm_sub_le _ _).trans (add_le_add (hC w) hF)).trans_eq (by ring)
  have h := integral_norm_sq_sub_mean_le_of_good_event (μ := μ)
    ((continuous_traceResolvent z.re z.im hz).measurable) f hG (by positivity) hGood hGlobal
  apply (Real.sqrt_le_sqrt h).trans
  calc
    _ ≤ Real.sqrt (((K+2)/(N*a))^2+(2/a)^2*(1/N^2)) := by
      exact Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hProb (sq_nonneg _)))
    _ ≤ Real.sqrt (((K+4)/(N*a))^2) := by
      apply Real.sqrt_le_sqrt
      field_simp [hN.ne',ha.ne']
      nlinarith only [hK]
    _ = _ := Real.sqrt_sq (by positivity)

/-- The three actual variance bounds give the normalized T1 deletion
budget without replacing any centered quantity by an uncentered one. -/
theorem deformedShift_T1_deletionProfile_le {N a q C V x y z K s : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hq : 0 < q)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hx : x ≤ C/(N*a^3)) (hy : y ≤ V/(N*q)) (hz : z ≤ ((K+4)/(N*a))^2) :
    N*(Real.sqrt x/N+|s| * Real.sqrt y*Real.sqrt z) ≤
      Real.sqrt C/Real.sqrt (N*a^3)+|s| * Real.sqrt V*(K+4)/(a*Real.sqrt (N*q)) := by
  have hx' := Real.sqrt_le_sqrt hx
  have hy' := Real.sqrt_le_sqrt hy
  have hz' := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_div hC] at hx'
  rw [Real.sqrt_div hV] at hy'
  rw [Real.sqrt_sq (by positivity)] at hz'
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hx' hN.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left hy' (abs_nonneg _)) hz'
      (Real.sqrt_nonneg _) (by positivity))) hN.le).trans_eq ?_
  have hnq : 0 < Real.sqrt (N*q) := Real.sqrt_pos.2 (mul_pos hN hq)
  have hna : 0 < Real.sqrt (N*a^3) := Real.sqrt_pos.2 (mul_pos hN (pow_pos ha _))
  field_simp [hN.ne',ha.ne',hnq.ne',hna.ne']

end LevyProbe
