module

public import Gaussian.ShortRangeOriginalGoodCrossing
public import Gaussian.ShortRangeCutoffSafetyGeometry

/-! The physical stopping event controls the original selected kernel on a later window. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal ContDiff

namespace LevyProbe

/-- The original selected cutoff kernel has the finite-window entry tail
whenever the original regularity event supplies the displayed spatial bounds.
The adapted cutoff event is constructed from the actual observations. -/
theorem measure_shortRange_originalCutoffTail_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n left right localRadius rateRadius driftRadius outerLeft outerRight : ℕ}
    (hLocal : localRadius ≤ rateRadius) (hR : rateRadius ≤ driftRadius)
    {q U T : ℝ≥0} (hqU : q+U ≤ T)
    (X : Ω → DysonWindowPath n T) (hX : ∀ᵐ w ∂P, X w ∈ shortRangeDistinctParticlePaths n 0 T)
    (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ))
    (Y : Ω → DysonWindowPath n U) (hY : ∀ w, Y w ∈ shortRangeDistinctParticlePaths n 0 U)
    (hYE : ∀ᵐ w ∂P, Y w = dysonWindowLater hqU (X w-dysonWindowCommonRate n (center w)))
    (hPrefix : ∀ (s : ℝ≥0) (hs : s ≤ U), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (Y w)))
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s : ℝ≥0 => B i s w))
    (F reference : ℝ → Ω → Fin n → ℝ) (θ : ℝ → Ω → ℝ)
    (hFA : ∀ s : ℝ≥0, Measurable[ℱ s] (F s)) (hRefA : ∀ s : ℝ≥0, Measurable[ℱ s] (reference s))
    (hθA : ∀ s : ℝ≥0, Measurable[ℱ s] (θ s))
    (hFC : ∀ w, Continuous (fun s => F s w)) (hRefC : ∀ w, Continuous (fun s => reference s w))
    (hθC : ∀ w, Continuous (fun s => θ s w))
    (source target l r : Fin n) (hl : left ≤ l.val) (hr : r.val ≤ right)
    (hlOuter : outerLeft+driftRadius ≤ l.val) (hrOuter : r.val+driftRadius ≤ outerRight)
    (good : Set Ω) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b u v margin N ν K S E C H p δ L σ : ℝ}
    (hMargin : 0 < margin) (hN : 0 < N) (hν : 0 ≤ ν) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hC : 0 < C) (hH : 0 ≤ H) (hδ : 0 < δ) (hσ : σ^2 = 2/N)
    (hSmall : ν*(S*(rateRadius:ℝ)+2*E)/2 ≤ 1) (hError : 4*N*C*E ≤ (localRadius:ℝ))
    (hPlateL : ∀ x ≤ a, ψ x = u) (hPlateR : ∀ x ≥ b, ψ x = v)
    (hψ₁ : ∀ x, |deriv ψ x| ≤ 1) (hψ₂ : ∀ x, |deriv (deriv ψ) x| ≤ K) :
    let x (s : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg U) (Y w) s
    let d (s : ℝ) (w : Ω) := shortRangeAnchoredDrift (shortRangeIndexNeighbors left right driftRadius) N
      (x s w) (F s w) (θ s w)
    let Λ := (2*(rateRadius:ℝ))*(Real.exp 1*ν^2/N)+(ν^2/2+ν*K/2)*(2*(localRadius:ℝ)/N)+
      ν*(2*(2*C)*(1+Real.log (n:ℝ))+H)+(ν^2+ν*K)/N
    (∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) U, ∀ i,
      x s w i = x 0 w i+σ*(B i s.toNNReal w-B i 0 w)+∫ z in (0:ℝ)..s, d z w i) →
    (∀ᵐ w ∂P, w ∈ good → ∀ s ∈ Icc (0:ℝ) U,
      shortRangeCutoffSafe outerLeft outerRight l r source target ψ a b margin N C S E H ν L p
        (x 0 w) (x s w) (reference s w) (F s w) (θ s w)) →
    P (good ∩ {w | ∃ t ∈ Icc (q:ℝ) ((q:ℝ)+(U:ℝ)),
      δ < |shortRangeMeasurableParticleKernel left right rateRadius N⁻¹ target source (X w,((q:ℝ),t))|}) ≤
      ENNReal.ofReal (Real.exp (Λ*(U:ℝ))*Real.exp (ν*L)/(Real.exp p*δ^2)) := by
  intro x d Λ hSDE hGood
  let G (s : ℝ) : Set Ω := {w | shortRangeCutoffSafe outerLeft outerRight l r source target
    ψ a b margin N C S E H ν L p (x 0 w) (x s w) (reference s w) (F s w) (θ s w)}
  have hxA := measurable_extendDysonWindowPath_of_adapted_prefix Y hPrefix
  have hxC w := continuous_extendDysonWindowPath (NNReal.coe_nonneg U) (Y w)
  obtain ⟨hGA,hGO,hGuard⟩ := shortRange_cutoff_safetyGeometry (P:=P) l r source target hl hr hlOuter hrOuter
    x reference F θ ψ hxA hRefA hFA hθA hxC hRefC hFC hθC hψ.continuous
      (a:=a) (b:=b) (S:=S) (H:=H) (ν:=ν) (L:=L) (p:=p) hMargin hN hC hError
  have hTail := measure_shortRangeAnchoredColumn_entryTail_le (P:=P) (ℱ:=ℱ) hLocal hR
    hB hBC U Y hY hPrefix F reference θ hFA hθA hFC hθC source target l r hl hr
    ((Nat.add_le_add_left hR outerLeft).trans hlOuter) ((Nat.add_le_add_left hR r.val).trans hrOuter)
    G hGA hGO hψ hN hν hK hS (show 0 < 2*C by positivity) hH hδ hσ hSmall hPlateL hPlateR hψ₁ hψ₂ hSDE
    (fun s _ w hw => by
      obtain ⟨hXL,hXR,hFar⟩ := hGuard s w hw
      obtain ⟨hM,_,_,hRig,hClass,_,hForce,_,_⟩ := hw
      exact ⟨hM,hXL,hXR,hRig,hClass,hForce,hFar⟩)
    (.of_forall fun w hw => by
      obtain ⟨_,_,_,_,_,_,_,hInit,_⟩ := hw
      exact hInit)
    (fun s _ w hw => by
      obtain ⟨_,_,_,_,_,_,_,_,hFar⟩ := hw
      exact hFar)
  exact measure_shortRange_originalGoodCrossing_le hqU left right rateRadius (inv_nonneg.mpr hN.le)
    X hX center Y hYE source target good G hGood hTail

end LevyProbe
