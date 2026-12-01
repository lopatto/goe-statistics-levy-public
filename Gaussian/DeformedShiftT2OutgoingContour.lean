module

public import Gaussian.DeformedShiftT2InnerOutgoing
public import Gaussian.DeformedShiftT2CentralRectangle
import Gaussian.GOEConditioning

/-! The retained central outer integral of the true outgoing inner
covariance has the two-sided Ward bound at the same native clock. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Function
open scoped NNReal ENNReal Interval Topology

namespace LevyProbe

theorem integral_norm_le_rootMoment_of_memLp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    (∫ w, ‖X w‖ ∂μ) ≤ Real.sqrt (∫ w, ‖X w‖^2 ∂μ) := by
  have hConj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_norm_le_Lp_mul_Lq hConj
    (show MemLp X (ENNReal.ofReal (2:ℝ)) μ by simpa using hX)
    (show MemLp (fun _ : Ω => (1:ℂ)) (ENNReal.ofReal (2:ℝ)) μ from memLp_const _)
  simpa only [norm_one,one_pow,mul_one,Real.one_rpow,integral_const,probReal_univ,one_smul,
    one_div,Real.sqrt_eq_rpow,Real.rpow_two] using h

set_option maxHeartbeats 1000000 in
theorem eventually_norm_integral_deformedShiftT2_inner_outgoing_contour_le
    {density : ℝ≥0} (hρ : 0 < density) {h : ℝ} (hh : 0 < h) :
    ∃ D > (0:ℝ), ∀ᶠ n : ℕ in atTop, 0 < n → ∀ (u : UpperEntries n)
      (_hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) (t : ℝ), 0 < t →
      t ≤ min 1 (min (h/4) ((h/4)^2/4)) → t ≤ h →
      ∀ (time cutoff : ℝ≥0) (r : ℝ) {R q ε A c₀ C M : ℝ},
        0 < time → time ≤ 1 → time ≤ cutoff → (time:ℝ) ≤ r →
        1 ≤ R → h < R → 1 ≤ (density:ℝ)*R → Real.sqrt n ≤ R →
        0 < q → 2*r/(density:ℝ) < q → q < R → 0 < ε → ε ≤ t →
        0 < A → 0 < c₀ → 0 ≤ C → 0 ≤ M → ∀ s : ℝ,
        let μ := gaussianFrom u t
        let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
        let χ := scaledShiftCutoff R
        let T := uncurry (helfferDbarTwice f χ)
        let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
        let S' := deformedShiftVarianceContourCentralRegion q ε h
        (∀ z : ℂ, z.re ∈ Icc (-q) q → |z.im| ∈ Icc ε h →
          c₀ ≤ ‖1-deformedShiftExpectedSchurResponse u t z‖) →
        (∀ z : ℂ, z.re ∈ Icc (-q) q → |z.im| ∈ Icc ε h →
          (∑ i : Fin n, ‖(deformedShiftMeanSchurDenominator u i t z)⁻¹‖^2)/(n:ℝ) ≤
            C/(|z.im|+t/(2*A))) →
        (∀ z : ℂ, z.re ∈ Icc (-q) q → |z.im| ∈ Icc ε h → ∀ i : Fin n,
          Real.sqrt (∫ w, ‖deformedShiftT2OuterWeight u t f i s z w‖^2 ∂μ) ≤
            M*(t/Real.sqrt ((n:ℝ)*|z.im|)+Real.sqrt (t/(n:ℝ)))) →
        let F := deformedShiftT2OffRealSolved u t f s T (S \ S')
        ‖∫ p in S', T p*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤
          D*(C*M/c₀)*Real.sqrt t*(2+Real.log (2*R/h))*(10*A+4+Real.log (h/t)) := by
  obtain ⟨E,hE,hOut⟩ := eventually_norm_integral_deformedShiftT2_inner_outgoing_le hρ hh
  obtain ⟨B,hB,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  refine ⟨2*B*E,by positivity,?_⟩
  filter_upwards [hOut] with n hOut
  intro hn u hu t ht htHi hTh time cutoff r R q ε A c₀ C M hTime hTime₁ hCut hr hR₁ hhR hρR
    hRbig hq hGap hqR hε hεt hA hc₀ hC hM s μ f χ T S S' hStab hWard hMoment F
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let N := (n:ℝ)
  let Q := (1+Real.log (2*R/h))/Real.sqrt N+1/R
  let P := E*Q*M
  let Z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hρ₀ : 0 < (density:ℝ) := hρ
  have hεh := hεt.trans hTh
  have hq' : -q ≤ q := by linarith only [hq]
  obtain ⟨hf,hfs,_,_,_,hLf,_,hFlatf,_,_⟩ :=
    hTest time cutoff r R hTime hTime₁ hCut hr hR hρR
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hχ₁ : ContDiff ℝ 1 χ := (contDiff_scaledShiftCutoff R).of_le (by simp)
  have hT : Continuous T := continuous_uncurry_helfferDbarTwice hf₂ hχ₁
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable
  have hS' : MeasurableSet S' := (measurableSet_Icc.prod
    ((measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)))
  have hD : MeasurableSet (S \ S') := hS.diff hS'
  have hD₀ (p : ℝ × ℝ) (hp : p ∈ S \ S') : p.2 ≠ 0 := abs_pos.mp (hε.trans_le hp.1)
  have hχD (y : ℝ) (hy : |y| < R) : deriv χ y=0 :=
    (eventuallyEq_one_scaledShiftCutoff hR hy).deriv_eq.trans (deriv_const _ _)
  have hEI : IntegrableOn (fun p => 2*‖T p‖/|p.2|) (S \ S') :=
    (integrable_helfferDbarTwice_div_abs_height hf₂ hχ₁ hfs (hasCompactSupport_scaledShiftCutoff hR)
      hR hχD).integrableOn
  have hLog : 0 ≤ Real.log (2*R/h) := Real.log_nonneg
    ((le_div_iff₀ hh).mpr (by linarith only [hR,hhR]))
  have hP : 0 ≤ P := by unfold P Q; positivity
  have hY (y : ℝ) (hy : y ∈ Icc ε h) : 0 < y := hε.trans_le hy.1
  have hF₀ (x : ℝ) (hx : |x|=q) : deriv f x=0 := hFlatf x
    (by rwa [hx]) (by
      rw [hx,mul_comm (density:ℝ) q]
      exact (div_lt_iff₀ hρ₀).mp hGap)
  have hLf' : (∫ x in (-q)..q, |deriv f x|) ≤ B := by
    have hI : Integrable (deriv f) :=
      (contDiff_infty_iff_deriv.mp hf).2.continuous.integrable_of_hasCompactSupport hfs.deriv
    rw [intervalIntegral.integral_of_le hq']
    exact (setIntegral_le_integral hI.abs (ae_of_all _ fun _ => abs_nonneg _)).trans hLf
  have hSite (z : ℂ) (hx : z.re ∈ Icc (-q) q) (hy : |z.im| ∈ Icc ε h) (i : Fin n) :
      ‖deformedShiftT2OffRealSite u t f i s T (S \ S') z‖ ≤
        P*(t/Real.sqrt (N*|z.im|)+Real.sqrt (t/N)) := by
    let W := deformedShiftT2OuterWeight u t f i s z
    let L := Real.sqrt (∫ w, ‖W w‖^2 ∂μ)
    have hz : z.im ≠ 0 := abs_pos.mp (hY _ hy)
    obtain ⟨hW,hW₂⟩ := measurable_memLp_deformedShiftT2OuterWeight u hu ht.le hf.continuous.measurable i s hz
    have hJ := hOut u hu i t ht htHi W hW hW₂ time cutoff r hTime hTime₁ hCut hr hR₁
      hhR hρR hGap hε hεh
    have hWL : (∫ w, ‖W w‖ ∂μ) ≤ L := integral_norm_le_rootMoment_of_memLp hW₂
    have hJ' :
        ‖deformedShiftT2OffRealSite u t f i s T (S \ S') z‖ ≤
          E*((L/Real.sqrt N)*(1+Real.log (2*R/h))+(∫ w, ‖W w‖ ∂μ)/R) := hJ
    calc
      _ ≤ _ := hJ'
      _ ≤ E*((L/Real.sqrt N)*(1+Real.log (2*R/h))+L/R) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hWL hR.le)) hE.le
      _ = E*Q*L := by unfold Q; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hMoment z hx hy i) (by unfold Q; positivity)).trans_eq (by unfold P; ring)
  have hF := differentiableOn_deformedShiftT2OffRealSolved u hu ht.le hf.continuous.measurable s
    hT.measurable hD hD₀ hEI
  have hZ : Continuous Z := by unfold Z; fun_prop
  have hCtg : ContinuousOn (fun p => T p*F (Z p)) S' :=
    hT.continuousOn.mul (hF.continuousOn.comp hZ.continuousOn (fun p hp => by
      have hx : p.1 ∈ Icc (-q) q := hp.1
      have hy : |p.2| ∈ Icc ε h := hp.2
      have hRe : (Z p).re=p.1 := by simp [Z,Complex.mul_re]
      have hIm : (Z p).im=p.2 := by simp [Z,Complex.mul_im]
      exact ⟨by rw [hIm]; exact abs_pos.mp (hY _ hy),
        norm_pos_iff.mp (hc₀.trans_le (hStab (Z p) (by rwa [hRe]) (by rwa [hIm])))⟩))
  have hX {z : ℂ} (hz : z.re ∈ [[-q,q]]) : z.re ∈ Icc (-q) q := by rwa [uIcc_of_le hq'] at hz
  have hHt {y : ℝ} (hy : y ∈ [[ε,h]]) : y ∈ Icc ε h := by rwa [uIcc_of_le hεh] at hy
  have hBound := norm_integral_deformedShiftT2OffRealSolved_paired_contour_le
    hn u hu ht hf₂ hχ₁ (even_scaledShiftCutoff R) s hT.measurable hD hD₀ hEI
    hq' hε hεt hTh hA hB.le hc₀ hC hP
    (hF₀ (-q) (by simp [abs_of_pos hq])) (hF₀ q (abs_of_pos hq))
    (fun y hy => scaledShiftCutoff_eq_one hR (by rw [abs_of_pos (hY _ (hHt hy))]; exact (hHt hy).2.trans hhR.le))
    (fun y hy => hχD y (by rw [abs_of_pos (hY _ (hHt hy))]; exact (hHt hy).2.trans_lt hhR))
    hLf' (fun z hx hy => hStab z (hX hx) (hHt hy)) (fun z hx hy => hWard z (hX hx) (hHt hy))
    (fun z hx hy i => hSite z (hX hx) (hHt hy) i)
  rw [integral_deformedShiftVarianceContourCentralRegion_eq_paired_interval hq.le hε hεh hCtg]
  refine hBound.trans ?_
  have hRoot : Real.sqrt (N*t)=Real.sqrt N*Real.sqrt t := Real.sqrt_mul hN.le _
  have hScale :
      Real.sqrt (N*t)*Q ≤ Real.sqrt t*(2+Real.log (2*R/h)) := by
    rw [hRoot]
    have hg := (div_le_one hR).mpr hRbig
    have hEq : (Real.sqrt N*Real.sqrt t)*Q =
        Real.sqrt t*((1+Real.log (2*R/h))+Real.sqrt N/R) := by
      unfold Q
      field_simp [(Real.sqrt_pos.mpr hN).ne',hR.ne']
    rw [hEq]
    have hSum : (1+Real.log (2*R/h))+Real.sqrt N/R ≤ (1+Real.log (2*R/h))+1 :=
      add_le_add le_rfl hg
    exact mul_le_mul_of_nonneg_left (hSum.trans_eq (by ring)) (Real.sqrt_nonneg t)
  have hC₀ : 0 ≤ 10*A+4+Real.log (h/t) :=
    by have := Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using hTh)); positivity
  calc
    _ = (2*B*E)*(C*M/c₀)*(Real.sqrt (N*t)*Q)*(10*A+4+Real.log (h/t)) := by unfold P; ring
    _ ≤ (2*B*E)*(C*M/c₀)*(Real.sqrt t*(2+Real.log (2*R/h)))*(10*A+4+Real.log (h/t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by positivity)) hC₀
    _ = _ := by ring

end LevyProbe
