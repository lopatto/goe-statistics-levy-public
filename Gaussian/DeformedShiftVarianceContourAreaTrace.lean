module

public import Gaussian.DeformedShiftVarianceContourArea

/-! The pure product trace after integration by parts in the outer
horizontal variable. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ContDiff

namespace LevyProbe

set_option maxHeartbeats 350000 in
theorem deformedShiftVarianceContourAreaPair_deriv_productTrace_eq_endpoint_sub
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {a b r h r' h' : ℝ} (hab : a ≤ b)
    (hNonreal : ∀ v ∈ Icc r h, v ≠ 0) (hNonreal' : ∀ v ∈ Icc r' h', v ≠ 0) :
    let D := Icc a b ×ˢ Icc r h
    let D' := Icc a b ×ˢ Icc r' h'
    let chart (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let B := deformedShiftSubordinateProductTrace u t
    let A := helfferDbarTwice f χ
    let E (w : ℂ) := ∫ y in Icc r h,
      A b y*B ((b:ℂ)+(y:ℂ)*Complex.I) w-A a y*B ((a:ℂ)+(y:ℂ)*Complex.I) w
    deformedShiftVarianceContourAreaPair f g χ D D'
      (fun z w => deriv (fun v => B v w) z) =
      ∫ q in D', helfferDbarTwice g χ q.1 q.2 *
        (E (chart q)-∫ p in D, helfferDbarTwice (deriv f) χ p.1 p.2*B (chart p) (chart q)) := by
  intro D D' chart B A E
  let S : Set ℂ := {z | z.im ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hB : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => B p.1 p.2) (S ×ˢ S) :=
    analyticOnNhd_deformedShiftSubordinateProductTrace hn u ht
  let T (p : ℂ × ℂ) := deriv (fun v => B v p.2) p.1
  have hDer : ContinuousOn T (S ×ˢ S) :=
    (analyticOnNhd_deriv_prod_first (hS.prod hS) hB).continuousOn
  have hChart : Continuous chart := by unfold chart; fun_prop
  have hP (p : ℝ × ℝ) (hp : p ∈ D) : chart p ∈ S := by
    simpa [chart,S,Complex.mul_im] using hNonreal p.2 hp.2
  have hQ (q : ℝ × ℝ) (hq : q ∈ D') : chart q ∈ S := by
    simpa [chart,S,Complex.mul_im] using hNonreal' q.2 hq.2
  have hA := continuous_uncurry_helfferDbarTwice (hf.of_le (by norm_num : (2:ℕ∞ω) ≤ 3)) hχ
  have hgC := continuous_uncurry_helfferDbarTwice hg hχ
  let F (p : (ℝ × ℝ) × (ℝ × ℝ)) := (chart p.1,chart p.2)
  have hPQ : Continuous F := (hChart.comp continuous_fst).prodMk (hChart.comp continuous_snd)
  have hMap : MapsTo F (D ×ˢ D') (S ×ˢ S) := fun p hp => ⟨hP p.1 hp.1,hQ p.2 hp.2⟩
  have hTC : ContinuousOn (T ∘ F) (D ×ˢ D') := hDer.comp hPQ.continuousOn hMap
  let W (p : (ℝ × ℝ) × (ℝ × ℝ)) := A p.1.1 p.1.2*helfferDbarTwice g χ p.2.1 p.2.2
  have hW : Continuous W := (hA.comp continuous_fst).mul (hgC.comp continuous_snd)
  let J (p : (ℝ × ℝ) × (ℝ × ℝ)) := W p*(T ∘ F) p
  have hJ : ContinuousOn J (D ×ˢ D') := hW.continuousOn.mul hTC
  have hJI : Integrable J ((volume.restrict D).prod (volume.restrict D')) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hJ.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  let L (p q : ℝ × ℝ) := J (p,q)
  have hLI : Integrable (uncurry L) ((volume.restrict D).prod (volume.restrict D')) := hJI
  change (∫ p in D, ∫ q in D', L p q) = _
  rw [integral_integral_swap hLI]
  apply setIntegral_congr_fun (show MeasurableSet D' from measurableSet_Icc.prod measurableSet_Icc)
  intro q hq
  let K (z : ℂ) := B z (chart q)
  have hK : DifferentiableOn ℂ K S := fun z hz =>
    (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u (z':=chart q) ht hz).differentiableAt.differentiableWithinAt
  have hIBP := integral_helfferDbarTwice_mul_deriv_holomorphic_rectangle hf hχ hab hNonreal hK
  have hFactor : (∫ p in D, L p q) = helfferDbarTwice g χ q.1 q.2 *
      (∫ p in D, A p.1 p.2*deriv K (chart p)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    change A p.1 p.2*helfferDbarTwice g χ q.1 q.2*deriv K (chart p) =
      helfferDbarTwice g χ q.1 q.2*(A p.1 p.2*deriv K (chart p))
    ring
  change (∫ p in D, L p q) = helfferDbarTwice g χ q.1 q.2 *
    (E (chart q)-∫ p in D, helfferDbarTwice (deriv f) χ p.1 p.2*B (chart p) (chart q))
  rw [hFactor]
  exact congrArg (helfferDbarTwice g χ q.1 q.2 * ·) hIBP

end LevyProbe
