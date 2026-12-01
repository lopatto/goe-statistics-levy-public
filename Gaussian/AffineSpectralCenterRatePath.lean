module

public import Gaussian.AffineSpectralCenterRateContinuity
public import Gaussian.AffineSpectralRankContinuity
public import Gaussian.AffineFreeCenterVelocity
public import Gaussian.ContinuousPathParameterDerivative

/-! Lifting the physical scalar center-rate derivative to compact positive-time paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval

namespace LevyProbe

/-- The scalar derivative of the real Stieltjes rate along a fixed physical rank. -/
def affineSpectralCenterRateSlope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (base speed : X → ℝ) (a t E : ℝ) (m : ℂ) : ℝ :=
  let f := affineSpectralKernel base speed a ((E:ℂ)+(t:ℂ)*m)
  let u := (∫ x, (speed x:ℂ)*f x ∂μ).im/m.im
  let K := ∫ x, (f x)^2 ∂μ
  let R := ∫ x, (speed x:ℂ)*(f x)^2 ∂μ
  ((((u:ℂ)*K-R)/(1-(t:ℂ)*K))).re

/-- At positive times the physical scalar derivative is the derivative of the entire
compact center-rate path. All parameter and time continuity of the selected branch
and fixed cumulative level are obtained from the branch conditions. -/
theorem exists_affineSpectralCenterRatePath_derivative
    {X K : Type*} [MeasurableSpace X] [MetricSpace K] [CompactSpace K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {time : K → ℝ} (ht : Continuous time) (hT : ∀ t, 0 < time t)
    (E : ℝ → K → ℝ) (M : ℝ → K → ℝ → ℂ) {lo hi c rank : ℝ} (hc : 0 < c)
    (hWindow : ∀ a ∈ Icc (0:ℝ) 1, ∀ t, E a t ∈ Ioo lo hi)
    (hIm : ∀ a ∈ Icc (0:ℝ) 1, ∀ t e, e ∈ Ioo lo hi → c ≤ (M a t e).im)
    (hFixed : ∀ a ∈ Icc (0:ℝ) 1, ∀ t e, e ∈ Ioo lo hi → M a t e =
      spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a))
        ((e:ℂ)+(time t:ℂ)*M a t e))
    (hRank : ∀ a ∈ Icc (0:ℝ) 1, ∀ t,
      affineFreeCDFAt μ base speed (time t) a (E a t:ℂ) (M a t (E a t)) = rank) :
    ∃ (rate slope : I → C(K,ℝ)),
      Continuous rate ∧ Continuous slope ∧
      (∀ (a : I) t, rate a t = (M a.val t (E a.val t)).re) ∧
      (∀ (a : I) t, slope a t = affineSpectralCenterRateSlope μ base speed
        a.val (time t) (E a.val t) (M a.val t (E a.val t))) ∧
      ∀ a : I, HasDerivWithinAt (fun b : ℝ => rate (projIcc 0 1 zero_le_one b))
        (slope a) (Icc 0 1) a.val := by
  let P := I × K
  let J := Icc (0:ℝ) 1
  let a (p : P) := p.1.val
  let τ (p : P) := time p.2
  let e (p : P) := E (a p) p.2
  let M' (p : P) (x : ℝ) := M (a p) p.2 x
  let m (p : P) := M' p (e p)
  have ha : Continuous a := continuous_subtype_val.comp continuous_fst
  have ht' : Continuous τ := ht.comp continuous_snd
  have hE (p : P) : e p ∈ Ioo lo hi := hWindow _ p.1.property _
  obtain ⟨he,hm⟩ := continuous_affineSpectralRank_of_fixed_level μ hBase hSpeed
    ha ht' (fun p : P => hT p.2) hc hE M'
    (fun p x hx => hIm _ p.1.property _ x hx)
    (fun p x hx => hFixed _ p.1.property _ x hx) (fun p => hRank _ p.1.property _)
  let r (p : P) := (m p).re
  let d (p : P) := affineSpectralCenterRateSlope μ base speed (a p) (τ p) (e p) (m p)
  have hr : Continuous r := Complex.continuous_re.comp hm
  have hd : Continuous d := continuous_affineSpectralCenterRateSlope_of_branch μ hBase hSpeed hD
    ha ht' he hm (fun p => hT p.2)
    (fun p => hc.trans_le (hIm _ p.1.property _ _ (hE p)))
    (fun p => hFixed _ p.1.property _ _ (hE p))
  let rate (b : I) : C(K,ℝ) := ⟨fun t => r (b,t),hr.comp (continuous_const.prodMk continuous_id)⟩
  let slope (b : I) : C(K,ℝ) := ⟨fun t => d (b,t),hd.comp (continuous_const.prodMk continuous_id)⟩
  have hRateC : Continuous rate := ContinuousMap.continuous_of_continuous_uncurry rate hr
  have hSlopeC : Continuous slope := ContinuousMap.continuous_of_continuous_uncurry slope hd
  refine ⟨rate,slope,hRateC,hSlopeC,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  let q := projIcc (0:ℝ) 1 zero_le_one
  have hq (a : I) : q a.val = a := projIcc_of_mem _ a.property
  have hq' (b : ℝ) (hb : b ∈ J) : (q b).val = b :=
    congrArg Subtype.val (projIcc_of_mem _ hb)
  have hPoint (b : ℝ) (hb : b ∈ J) (t : K) :
      HasDerivWithinAt (fun x : ℝ => rate (q x) t) (slope (q b) t) J b := by
    let W := J ×ˢ Ioo lo hi
    let pair (p : W) := p.val
    have hP : Continuous pair := continuous_subtype_val
    have hC : ContinuousOn (fun p : ℝ × ℝ => M p.1 t p.2) W := by
      apply continuousOn_iff_continuous_domRestrict.2
      exact continuous_affineSpectralBranch_of_fixed μ hBase hSpeed
        (continuous_fst.comp hP) continuous_const (continuous_snd.comp hP)
        (fun _ => hT t) hc (fun p => hIm _ p.property.1 _ _ p.property.2)
        (fun p => hFixed _ p.property.1 _ _ p.property.2)
    have hD' := (hasDerivWithinAt_affineFreeCenter_and_drift μ hBase hSpeed hD hb (hT t)
      (m:=fun a x => M a t x) (E:=fun a => E a t)
      (fun a ha => hWindow a ha t) hC
      (fun a ha x hx => ⟨hc.trans_le (hIm a ha t x hx),hFixed a ha t x hx⟩)
      (fun a ha => (hRank a ha t).trans (hRank b hb t).symm)).2.2
    change HasDerivWithinAt (fun a : ℝ => (M a t (E a t)).re)
      (affineSpectralCenterRateSlope μ base speed b (time t) (E b t) (M b t (E b t))) J b at hD'
    change HasDerivWithinAt (fun a : ℝ => (M (q a).val t (E (q a).val t)).re)
      (affineSpectralCenterRateSlope μ base speed (q b).val (time t)
        (E (q b).val t) (M (q b).val t (E (q b).val t))) J b
    rw [hq' b hb]
    exact hD'.congr (fun x hx => by rw [hq' x hx]) (by rw [hq' b hb])
  have hd' : Continuous (fun p : I × K => slope p.1 p.2) := by
    change Continuous d
    exact hd
  have hJt : Continuous (fun p : J × K => slope (q p.1.val) p.2) := by
    simpa only [hq] using hd'
  intro b
  have h := hasDerivWithinAt_continuousPath_of_pointwise b.property hPoint hJt
  simpa only [hq] using h

end LevyProbe
