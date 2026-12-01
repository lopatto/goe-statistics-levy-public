module

public import Gaussian.DysonPaddedShortenedForcing
public import Gaussian.ShortRangeAugmentedSurvival
public import Gaussian.ShortRangeCanonicalCaps
public import Gaussian.DysonRestartAdaptedPrefix

/-! The actual shortened equation on the same normalized Appendix C carrier.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
  {d : Bool → Ω → Fin (n+1) → ℝ}

local notation "Label" => Icc (0:ℝ) 1
local notation "Sample" => Ω × DysonPaddedBrownianSamples n

/-- For every fixed label, the same original padded carrier admits a strictly
ordered shortened path driven by its original Brownian signal and exterior
force. Its measurable selector, and each deterministic prefix, can be used
with the same augmented Brownian filtration as the full paths. -/
theorem exists_normalizedActualShortened
    (R : DysonPaddedPairWindow P Q T center outer gap d) (hd : ∀ k, Measurable (d k))
    {W : Fin (2*n+1) → DysonPaddedBrownianSamples n → C(ℝ≥0,ℝ)}
    (hWM : ∀ i, Measurable (W i))
    (hWB : ∀ i, IsBrownianReal (fun t ω => W i ω t) Q)
    (hWInd : iIndepFun (fun i ω t => W i ω t) Q)
    (hSignal : ∀ᵐ ω ∂Q, ∀ (t : Icc (0:ℝ) (normalizedHorizon n T)) i,
      R.normalizedSignal ω t i = Real.sqrt (2/((2*n+1:ℕ):ℝ))*W i ω t.val.toNNReal)
    {b : Label → ℝ} (hb : Measurable b) {U : ℝ≥0} (hU₀ : 0 < U)
    (hU : (U:ℝ) ≤ normalizedHorizon n T)
    {m : Ω × Label → C(Icc (0:ℝ) (U:ℝ),ℝ)} (hm : Measurable m)
    (J : Fin (2*n+1) → Finset (Fin (2*n+1))) (ext : Finset (Fin (2*n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (hAdj : ∀ i : Fin (2*n), i.succ ∈ J i.castSucc) :
    let N := ((2*n+1:ℕ):ℝ)
    let B := fun i t ω => W i ω t
    let Z (p : Sample × Label) := restrictDysonWindowPath hU (R.normalizedPath (b p.2) p.2 p.1)
    let F (p : Sample × Label) := shortRangeExteriorForcePath J ext N (Z p) (m (p.1.1,p.2))
    let C (p : Sample) := restrictDysonWindowPath hU (R.normalizedSignal p.2)
    ∃ X : Sample × Label → DysonWindowPath (2*n+1) U,
      Measurable X ∧
      (∀ (a : Label) (r : ℝ≥0) (hr : r ≤ U), Measurable[dysonBrownianProductFiltration P Q B r]
        (fun p => restrictDysonWindowPath (show (r:ℝ) ≤ U by exact_mod_cast hr) (X (p,a)))) ∧
      ∀ a : Label, ∀ᵐ p ∂(P.prod Q),
        AdditiveDriftWindowSolves (NNReal.coe_nonneg U) (shortRangeMaskedDysonRepulsion J N)
          (normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) (b a) a p)
          (C p+dysonWindowSignalPrimitive (NNReal.coe_nonneg U) (F (p,a))) (X (p,a)) ∧
        ∀ t, StrictMono (X (p,a) t) := by
  intro N B Z F C
  let hU' := NNReal.coe_nonneg U
  let z (p : Sample × Label) :=
    normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) (b p.2) p.2 p.1
  let ℱ := dysonBrownianProductFiltration P Q B
  let σ := Real.sqrt (2/N)
  let D (p : Sample × Label) := extendDysonWindowPath hU' (F p)
  have hN : 0 < N := by dsimp [N]; positivity
  have hdCont (p : Sample × Label) : Continuous (D p) := continuous_extendDysonWindowPath hU' (F p)
  obtain ⟨γ,hγ,hγM,hLim⟩ := exists_dysonCap_sequence
  have hObserve (r : ℝ≥0) (hr : r ≤ U) :
      Measurable[ℱ r] (fun p => restrictDysonWindowPath (show (r:ℝ) ≤ U by exact_mod_cast hr) (C p)) := by
    let h : (r:ℝ) ≤ U := by exact_mod_cast hr
    obtain ⟨_,_,_,hSignalPrefix⟩ := R.exists_normalizedSignalPrefix_brownianPastFactor hSignal (h.trans hU)
    exact hSignalPrefix
  have hNoise (r : ℝ≥0) (hr : r ≤ U) (i : Fin (2*n+1)) :
      ∀ᵐ p ∂(P.prod Q), extendDysonWindowPath hU' (C p) r i = σ*W i p.2 r := by
    let liftQ : Sample → DysonPaddedBrownianSamples n := Prod.snd
    have hLift : MeasurePreserving liftQ (P.prod Q) Q := measurePreserving_snd
    filter_upwards [hLift.quasiMeasurePreserving.ae hSignal] with p hp
    have h : (r:ℝ) ∈ Icc (0:ℝ) U := ⟨NNReal.coe_nonneg r,by exact_mod_cast hr⟩
    rw [extendDysonWindowPath_of_mem hU' _ h]
    change R.normalizedSignal p.2 ⟨r,h.1,h.2.trans hU⟩ i = σ*W i p.2 r
    simpa only [Real.toNNReal_coe] using hp ⟨r,h.1,h.2.trans hU⟩ i
  have hStartM := measurable_normalizedStart_original (center:=center) (outer:=outer) (gap:=gap) hd hb
  have hz : Measurable z := hStartM.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hz₀ (a : Label) : Measurable[ℱ 0] (fun p => z (p,a)) :=
    measurable_start_dysonBrownianProductFiltration 0 (hStartM.comp (measurable_id.prodMk measurable_const))
  have hzOrd (a : Label) : ∀ᵐ p ∂(P.prod Q), StrictMono (z (p,a)) := by
    filter_upwards [R.ae_normalized_graph b] with p hp
    have hZ : extendDysonWindowPath (normalizedHorizon_nonneg n T)
        (R.normalizedPath (b a) a p) 0 = z (p,a) := (hp a).1
    rw [← hZ]
    exact (hp a).2.strictMono 0 ⟨le_rfl,normalizedHorizon_nonneg n T⟩
  have hC : Measurable C := (measurable_restrictDysonWindowPath hU).comp
    (R.measurable_normalizedSignal.comp measurable_snd)
  obtain ⟨hF,hFPrefix⟩ := R.measurable_normalizedExteriorForce_prefix hd hSignal hb hU hm J ext
  let prim {r : ℝ≥0} := dysonWindowSignalPrimitive (n:=2*n+1) (NNReal.coe_nonneg r)
  have hPrim (r : ℝ≥0) : Measurable (prim (r:=r)) :=
    (lipschitzWith_dysonWindowSignalPrimitive (NNReal.coe_nonneg r)).continuous.measurable
  have hΦ (a : Label) (r : ℝ≥0) (hr : r ≤ U) :
      Measurable[ℱ r] (fun p =>
        restrictDysonWindowPath (show (r:ℝ) ≤ U by exact_mod_cast hr) (prim (F (p,a)))) := by
    change Measurable[ℱ r] (fun p => restrictDysonWindowPath
      (show (r:ℝ) ≤ U by exact_mod_cast hr) (dysonWindowSignalPrimitive hU' (F (p,a))))
    simp_rw [restrict_dysonWindowSignalPrimitive (NNReal.coe_nonneg r)]
    exact (hPrim r).comp (hFPrefix a r hr)
  have hRestart (a : Label) (q : ℝ≥0) (_hq : 0 < q) (hqT : q ≤ U) (r : ℝ≥0)
      (hr : (r:ℝ) ≤ (U:ℝ)-(q:ℝ)) :
      Measurable[ℱ (q+r)] (fun p =>
        restrictDysonWindowPath hr (dysonWindowRestartForce (show (q:ℝ) ≤ U by exact_mod_cast hqT)
          (hdCont (p,a)).continuousOn)) := by
    have hMeas := measurable_restartDysonWindowPath_prefix (ℱ:=ℱ) hqT
      (fun p => F (p,a)) (hFPrefix a) r hr
    have he : (fun p : Sample => restrictDysonWindowPath hr
        (translateDysonWindowPath (NNReal.coe_nonneg q) (show (q:ℝ) ≤ U by exact_mod_cast hqT) (F (p,a)))) =
        (fun p => restrictDysonWindowPath hr (dysonWindowRestartForce
          (show (q:ℝ) ≤ U by exact_mod_cast hqT) (hdCont (p,a)).continuousOn)) := by
      funext p
      apply ContinuousMap.ext
      intro t
      have ht : (t.val+(q:ℝ)) ∈ Icc (0:ℝ) U :=
        ⟨add_nonneg t.property.1 (NNReal.coe_nonneg q),
          le_sub_iff_add_le.mp (t.property.2.trans hr)⟩
      change F (p,a) ⟨_,ht⟩ = D (p,a) (t.val+(q:ℝ))
      exact (extendDysonWindowPath_of_mem hU' _ ht).symm
    rw [← he]
    exact hMeas
  have hWM' (i : Fin (2*n+1)) (t : ℝ≥0) : Measurable (B i t) :=
    (ContinuousMap.measurable_eval t).comp (hWM i)
  let raw (r : ℝ≥0) := MeasurableSpace.comap (dysonBrownianProductPast (Ω:=Ω) B r) inferInstance
  have hRaw : Monotone raw := monotone_dysonBrownianProductPast_comap B
  have hJoint (K : Finset (Fin (2*n+1))) (q a b : ℝ≥0) (hab : a ≤ b) :
      let Δ (w : Sample) (i : K) := σ*(W i.val w.2 (q+b)-W i.val w.2 (q+a))
      HasLaw Δ (Measure.pi fun _ : K => gaussianReal 0
        ⟨(2/N)*((b:ℝ)-(a:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))⟩)
        (P.prod Q) ∧ Indep (MeasurableSpace.comap Δ inferInstance) (ℱ (q+a)) (P.prod Q) := by
    have hTime : q+a ≤ q+b := by gcongr
    let e : K ↪ Fin (2*n+1) := ⟨Subtype.val,Subtype.val_injective⟩
    have h := hasLaw_indep_brownianProduct_clusterIncrement (κ:=K) (P:=P) hWB hWInd hWM'
      hTime e σ
    have hVar : σ^2*(((q+b)-(q+a):ℝ≥0):ℝ) = (2/N)*((b:ℝ)-(a:ℝ)) := by
      dsimp only [σ]
      rw [NNReal.coe_sub hTime,NNReal.coe_add,NNReal.coe_add,add_sub_add_left_eq_sub,
        Real.sq_sqrt (by positivity : 0 ≤ 2/N)]
    simpa only [hVar,e,Function.Embedding.coeFn_mk] using h
  obtain ⟨X,hX,hAdapted,hEq⟩ := exists_shortRange_augmentedUncappedAdapted raw hRaw
    (isFilteredPreBrownianReal_brownianProductCoordinates (P:=P) hWB hWInd hWM')
    hU₀ J hSym hNo hAdj hN γ hγ hγM hLim
    (z:=z) (W:=C) (d:=D)
    (fun p => (hdCont p).intervalIntegrable 0 (U:ℝ)) (fun _ _ _ p => (hdCont p).continuousOn)
    hz hC ((hPrim U).comp hF) hz₀ hObserve
    hΦ hNoise hRestart hJoint hzOrd
  exact ⟨X,hX,hAdapted,hEq⟩

end DysonPaddedPairWindow
end LevyProbe
