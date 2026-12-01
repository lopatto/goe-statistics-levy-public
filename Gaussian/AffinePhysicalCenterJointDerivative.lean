module

public import Gaussian.AffineSpectralCenterRatePath

/-! Exact label derivatives and their joint continuity on the punctured time window. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace LevyProbe

/-- No positive lower cutoff on time is needed for the joint continuity of
the exact scalar derivative on the positive-time strip. -/
theorem affinePhysicalCenter_joint_label_derivative
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    (E : ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ → ℂ)
    {T low high c rank : ℝ} (hc : 0 < c) :
    let J := Icc (0:ℝ) 1
    let S := Ioc (0:ℝ) T
    let d := fun a t => affineSpectralCenterRateSlope μ base speed a t (E a t) (M a t (E a t))
    (∀ a ∈ J, ∀ t ∈ S, E a t ∈ Ioo low high) →
    (∀ a ∈ J, ∀ t ∈ S, ∀ e ∈ Ioo low high, c ≤ (M a t e).im) →
    (∀ a ∈ J, ∀ t ∈ S, ∀ e ∈ Ioo low high, M a t e =
      spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a)) ((e:ℂ)+(t:ℂ)*M a t e)) →
    (∀ a ∈ J, ∀ t ∈ S, affineFreeCDFAt μ base speed t a (E a t:ℂ) (M a t (E a t)) = rank) →
    Continuous (fun p : J × S => d p.1.val p.2.val) ∧
    ∀ a ∈ J, ∀ t ∈ S, HasDerivWithinAt (fun b : ℝ => (M b t (E b t)).re) (d a t) J a := by
  intro J S d hE hM hFix hRank
  let P := J × S
  let a (p : P) := p.1.val
  let t (p : P) := p.2.val
  let e (p : P) := E (a p) (t p)
  let M' (p : P) := M (a p) (t p)
  let m (p : P) := M' p (e p)
  have ha : Continuous a := continuous_subtype_val.comp continuous_fst
  have ht : Continuous t := continuous_subtype_val.comp continuous_snd
  obtain ⟨hEC,hMC⟩ := continuous_affineSpectralRank_of_fixed_level μ hBase hSpeed ha ht
    (fun p => p.2.property.1) hc (fun p => hE _ p.1.property _ p.2.property) M'
    (fun p u hu => hM _ p.1.property _ p.2.property _ hu)
    (fun p u hu => hFix _ p.1.property _ p.2.property _ hu)
    (fun p => hRank _ p.1.property _ p.2.property)
  refine ⟨?_,?_⟩
  · exact continuous_affineSpectralCenterRateSlope_of_branch μ hBase hSpeed hD ha ht hEC hMC
      (fun p => p.2.property.1) (fun p => hc.trans_le (hM _ p.1.property _ p.2.property _ (hE _ p.1.property _ p.2.property)))
      (fun p => hFix _ p.1.property _ p.2.property _ (hE _ p.1.property _ p.2.property))
  · intro b hb s hs
    let W := J ×ˢ Ioo low high
    let pair (p : W) := p.val
    have hPair : Continuous pair := continuous_subtype_val
    have hC : ContinuousOn (fun p : ℝ×ℝ => M p.1 s p.2) W := by
      apply continuousOn_iff_continuous_domRestrict.2
      exact continuous_affineSpectralBranch_of_fixed μ hBase hSpeed
        (continuous_fst.comp hPair) continuous_const (continuous_snd.comp hPair)
        (fun _ => hs.1) hc
        (fun p => hM _ p.property.1 s hs _ p.property.2)
        (fun p => hFix _ p.property.1 s hs _ p.property.2)
    exact (hasDerivWithinAt_affineFreeCenter_and_drift μ hBase hSpeed hD hb hs.1
      (m := fun b e => M b s e) (E := fun b => E b s)
      (fun b hb' => hE b hb' s hs) hC
      (fun b hb' e he => ⟨hc.trans_le (hM b hb' s hs e he),hFix b hb' s hs e he⟩)
      (fun b hb' => (hRank b hb' s hs).trans (hRank _ hb s hs).symm)).2.2

end LevyProbe
