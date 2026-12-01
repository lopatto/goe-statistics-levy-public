module

public import Gaussian.DysonPaddedActualFullPrefix
public import Gaussian.DysonPaddedActualShortened

/-! The observed canonical reference and both dynamics on the actual padded filtered carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- The genuine shortened dynamics, its original exterior signal, and the
measured reference have the same normalized carrier and time window.
The full fresh rank vector has its original Gaussian law and is independent
of the complete past of the observation filtration. -/
theorem exists_normalizedObservedShortenedFlow
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
    {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (hd : ∀ k, Measurable (d k)) (e : Bool → ℝ)
    {U : ℝ≥0} (hU₀ : 0 < U) (hU : (U:ℝ) ≤ normalizedHorizon n T)
    (J : Fin (2*n+1) → Finset (Fin (2*n+1))) (ext : Finset (Fin (2*n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (hAdj : ∀ i : Fin (2*n), i.succ ∈ J i.castSucc)
    (origin : Fin (2*n+1))
    {pos rates : Ω × Icc (0:ℝ) 1 → Fin (2*n+1) → C(Icc (0:ℝ) (U:ℝ),ℝ)}
    (hPos : Measurable pos) (hRates : Measurable rates) :
    let M := ((2*n+1:ℕ):ℝ)
    let A := Icc (0:ℝ) 1
    let Sample := Ω × DysonPaddedBrownianSamples n
    let hU₁ := NNReal.coe_nonneg U
    let b (a : A) := -dysonPaddedEnergyScale n*(a.val*e true+(1-a.val)*e false)
    let x := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e true
    let y := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e false
    let start (p : Sample) (a : A) := dysonInterpolateInitial a.val (x p) (y p)
    let C (p : Sample) := restrictDysonWindowPath hU (R.normalizedSignal p.2)
    let Z (p : Sample × A) := restrictDysonWindowPath hU (R.normalizedPath (b p.2) p.2 p.1)
    let Γ (p : Sample × A) := dysonWindowPack (2*n+1) (U:ℝ) (pos (p.1.1,p.2))
    let m (p : Sample × A) := rates (p.1.1,p.2)
    let F (p : Sample × A) := shortRangeExteriorForcePath J ext M (Z p) (m p origin)
    ∃ (W : Fin (2*n+1) → DysonPaddedBrownianSamples n → C(ℝ≥0,ℝ))
      (X : Sample × A → DysonWindowPath (2*n+1) U),
      let B := fun i t ω => W i ω t
      let rank (i : Fin (2*n+1)) (t : ℝ≥0) (p : Sample) := W i p.2 t
      let Obs := dysonBrownianProductFiltration P Q B
      Measurable x ∧ Measurable y ∧ Measurable C ∧ Measurable Z ∧ Measurable F ∧
      Measurable X ∧ Measurable Γ ∧ Measurable m ∧
      (∀ i, Measurable (W i) ∧ IsFilteredPreBrownianReal Obs (rank i) (P.prod Q)) ∧
      (∀ᵐ p ∂(P.prod Q), ∀ (t : Icc (0:ℝ) (U:ℝ)) i,
        C p t i = Real.sqrt (2*M⁻¹)*rank i t.val.toNNReal p) ∧
      (∀ s t : ℝ≥0, s ≤ t →
        let Δ (p : Sample) (i : Fin (2*n+1)) := rank i t p-rank i s p
        HasLaw Δ (Measure.pi fun _ : Fin (2*n+1) => gaussianReal 0 (t-s)) (P.prod Q) ∧
        Indep (Obs s) (MeasurableSpace.comap Δ inferInstance) (P.prod Q)) ∧
      (∀ a : A, Measurable[Obs 0] (fun p => Γ (p,a)) ∧ Measurable[Obs 0] (fun p => m (p,a))) ∧
      (∀ (a : A) (s : ℝ≥0) (hs : s ≤ U),
        Measurable[Obs s] (fun p => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X (p,a))) ∧
        Measurable[Obs s] (fun p => restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F (p,a)))) ∧
      (∀ᵐ p ∂(P.prod Q), Continuous (fun a => Z (p,a)) ∧ ∀ a : A,
        ((start p a,C p),Z (p,a)) ∈ dysonWindowSolutionGraph (2*n+1) hU₁) ∧
      ∀ a : A, ∀ᵐ p ∂(P.prod Q),
        AdditiveDriftWindowSolves hU₁ (shortRangeMaskedDysonRepulsion J M)
          (start p a) (C p+dysonWindowSignalPrimitive hU₁ (F (p,a))) (X (p,a)) ∧
        ∀ t, StrictMono (X (p,a) t) := by
  intro M A Sample hU₁ b x y start C Z Γ m F
  have hbC : Continuous b := continuous_const.mul
    ((continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const))
  have hb : Measurable b := hbC.measurable
  let m₀ (v : Ω × A) := rates v origin
  have hm₀ : Measurable m₀ := (measurable_pi_apply origin).comp hRates
  obtain ⟨W,hW,hBrown,hInd,hSignal,hFilter⟩ := R.exists_normalizedFilteredDriver
  let B := fun i t ω => W i ω t
  let Obs := dysonBrownianProductFiltration P Q B
  obtain ⟨X,hX,hXP,hActual⟩ :=
    R.exists_normalizedActualShortened hd hW hBrown hInd hSignal hb hU₀ hU hm₀ J ext hSym hNo hAdj
  obtain ⟨hF,hFP⟩ := R.measurable_normalizedExteriorForce_prefix hd hSignal hb hU hm₀ J ext
  have hx : Measurable x := measurable_normalizedStartPair hd e true
  have hy : Measurable y := measurable_normalizedStartPair hd e false
  have hC : Measurable C := (measurable_restrictDysonWindowPath hU).comp
    (R.measurable_normalizedSignal.comp measurable_snd)
  have hZ₁ : Measurable (fun p : Sample × A => R.normalizedPath (b p.2) p.2 p.1) :=
    (R.measurable_normalizedPath_joint hd hb).comp (measurable_snd.prodMk measurable_fst)
  have hZ : Measurable Z := (measurable_restrictDysonWindowPath hU).comp hZ₁
  let Γ₀ (v : Ω × A) := dysonWindowPack (2*n+1) (U:ℝ) (pos v)
  have hΓ₀ : Measurable Γ₀ := (dysonWindowPack (2*n+1) (U:ℝ)).continuous.measurable.comp hPos
  let seed (p : Sample × A) : Ω × A := (p.1.1,p.2)
  have hSeed : Measurable seed := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hΓ : Measurable Γ := hΓ₀.comp hSeed
  have hm : Measurable m := hRates.comp hSeed
  have hAtStart (a : A) :
      Measurable[Obs 0] (fun p => Γ (p,a)) ∧ Measurable[Obs 0] (fun p => m (p,a)) :=
    ⟨measurable_start_dysonBrownianProductFiltration 0 (hΓ₀.comp (measurable_id.prodMk measurable_const)),
      measurable_start_dysonBrownianProductFiltration 0 (hRates.comp (measurable_id.prodMk measurable_const))⟩
  refine ⟨W,X,hx,hy,hC,hZ,hF,hX,hΓ,hm,fun i => ⟨hW i,hFilter i⟩,?_,?_,hAtStart,
    fun a s hs => ⟨hXP a s hs,hFP a s hs⟩,R.ae_normalizedFullPrefix e hU₁ hU,?_⟩
  · have hLift : MeasurePreserving (Prod.snd : Sample → DysonPaddedBrownianSamples n) (P.prod Q) Q :=
      measurePreserving_snd
    filter_upwards [hLift.quasiMeasurePreserving.ae hSignal] with p hp t i
    change R.normalizedSignal p.2 ⟨t.val,t.property.1,t.property.2.trans hU⟩ i =
      Real.sqrt (2*M⁻¹)*W i p.2 t.val.toNNReal
    simpa only [div_eq_mul_inv,M] using hp ⟨t.val,t.property.1,t.property.2.trans hU⟩ i
  · intro s t hst
    have hBM (i : Fin (2*n+1)) (r : ℝ≥0) : Measurable (B i r) :=
      (ContinuousMap.measurable_eval r).comp (hW i)
    have h := hasLaw_indep_brownianProduct_clusterIncrement (P:=P) hBrown hInd hBM hst
      (Function.Embedding.refl (Fin (2*n+1))) 1
    have hVar : (⟨(1:ℝ)^2*((t-s:ℝ≥0):ℝ),by positivity⟩ : ℝ≥0) = t-s := by ext; norm_num
    exact ⟨by simpa only [Function.Embedding.refl_apply,one_mul,hVar] using h.1,
      by simpa only [Function.Embedding.refl_apply,one_mul] using h.2.symm⟩
  · intro a
    filter_upwards [hActual a] with p hp
    have hStart : normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) (b a) a p =
        start p a := normalizedStart_eq_affineCenteredInputs e a p
    have h := hp.1
    rw [hStart] at h
    exact ⟨h,hp.2⟩

end DysonPaddedPairWindow
end LevyProbe
