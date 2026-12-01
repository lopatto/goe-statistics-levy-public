module

public import Gaussian.DysonPaddedSignalPrefix
public import Gaussian.ShortRangeExteriorPastFactor

/-! Measurable exact shortened inputs on the normalized Appendix C carrier.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
private theorem measurable_exteriorForce_comp {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {U : ℝ} (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ)
    {Z : Ω → DysonWindowPath n U} {m : Ω → C(Icc (0:ℝ) U,ℝ)}
    (hZ : Measurable Z) (hm : Measurable m) :
    Measurable (fun p => shortRangeExteriorForcePath J ext N (Z p) (m p)) := by
  let E := DysonWindowPath n U × C(Icc (0:ℝ) U,ℝ)
  let g (v : E) := shortRangeExteriorForcePath J ext N v.1 v.2
  have hg : Measurable g := measurable_shortRangeExteriorForcePath J ext N
  change Measurable (g ∘ fun p => (Z p,m p))
  exact hg.comp (hZ.prodMk hm)

namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {T : ℝ≥0} {center : Bool → Fin (n+1)} {outer gap : ℝ}
  {d : Bool → Ω → Fin (n+1) → ℝ}

local notation "Label" => Icc (0:ℝ) 1
local notation "Sample" => Ω × DysonPaddedBrownianSamples n

/-- The true compressed starting array depends jointly measurably only on
the independent starting data and the interpolation label. -/
theorem measurable_normalizedStart_original (hd : ∀ k, Measurable (d k))
    {b : Label → ℝ} (hb : Measurable b) :
    Measurable (fun p : Ω × Label =>
      dysonPaddedEnergyScale n • dysonPaddedPairStart center outer gap (fun k => d k p.1) p.2.val +
        (fun _ => b p.2)) := by
  let y (k : Bool) (p : Ω × Label) := dysonPaddedStart (center k)
    (dysonPaddedAdaptiveOuter outer (d k p.1)) gap (d k p.1)
  have hy (k : Bool) : Measurable (y k) :=
    (continuous_dysonPaddedAdaptiveStart _ _ _).measurable.comp ((hd k).comp measurable_fst)
  have hα : Measurable (fun p : Ω × Label => p.2.val) := measurable_subtype_coe.comp measurable_snd
  have hAffine : Measurable (fun p : Ω × Label => dysonPaddedPairStart center outer gap (fun k => d k p.1) p.2.val) :=
    (hα.smul (hy true)).add ((measurable_const.sub hα).smul (hy false))
  have hκ : Measurable (fun _ : Ω × Label => dysonPaddedEnergyScale n) := measurable_const
  exact (hκ.smul hAffine).add (Measurable.of_eval fun _ => hb.comp measurable_snd)

set_option maxHeartbeats 550000 in
/-- The original exterior force uses the true padded normalized full paths.
Its compact prefixes are adapted because each scalar rate is a measurable
function of the independent starting data. -/
theorem measurable_normalizedExteriorForce_prefix
    (R : DysonPaddedPairWindow P Q T center outer gap d) (hd : ∀ k, Measurable (d k))
    {W : Fin (2*n+1) → DysonPaddedBrownianSamples n → C(ℝ≥0,ℝ)}
    (hSignal : ∀ᵐ ω ∂Q, ∀ (t : Icc (0:ℝ) (normalizedHorizon n T)) i,
      R.normalizedSignal ω t i = Real.sqrt (2/((2*n+1:ℕ):ℝ))*W i ω t.val.toNNReal)
    {b : Label → ℝ} (hb : Measurable b) {U : ℝ≥0} (hU : (U:ℝ) ≤ normalizedHorizon n T)
    {m : Ω × Label → C(Icc (0:ℝ) (U:ℝ),ℝ)} (hm : Measurable m)
    (J : Fin (2*n+1) → Finset (Fin (2*n+1))) (ext : Finset (Fin (2*n+1))) :
    let B := fun i t ω => W i ω t
    let F (p : Sample × Label) := shortRangeExteriorForcePath J ext ((2*n+1:ℕ):ℝ)
      (restrictDysonWindowPath hU (R.normalizedPath (b p.2) p.2 p.1)) (m (p.1.1,p.2))
    Measurable F ∧ ∀ (a : Label) (r : ℝ≥0) (hr : r ≤ U),
      Measurable[dysonBrownianProductFiltration P Q B r] (fun p : Sample =>
        restrictDysonWindowPath (show (r:ℝ) ≤ U by exact_mod_cast hr) (F (p,a))) := by
  intro B F
  let Z (p : Sample × Label) := restrictDysonWindowPath hU (R.normalizedPath (b p.2) p.2 p.1)
  let M (p : Sample × Label) := m (p.1.1,p.2)
  let N := ((2*n+1:ℕ):ℝ)
  let swap (p : Sample × Label) : Label × Sample := (p.2,p.1)
  have hSwap : Measurable swap := measurable_snd.prodMk measurable_fst
  have hOrig : Measurable (fun p : Label × Sample => R.normalizedPath (b p.1) p.1 p.2) :=
    R.measurable_normalizedPath_joint hd (b:=b) hb
  let restrict := restrictDysonWindowPath (n:=2*n+1) hU
  have hRestrict : Measurable restrict := measurable_restrictDysonWindowPath hU
  have hPathFull : Measurable (fun p : Sample × Label => R.normalizedPath (b p.2) p.2 p.1) :=
    hOrig.comp hSwap
  have hZ : Measurable Z := hRestrict.comp hPathFull
  let seed (p : Sample × Label) : Ω × Label := (p.1.1,p.2)
  have hSeed : Measurable seed := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hM : Measurable M := hm.comp hSeed
  have hF : Measurable F :=
    measurable_exteriorForce_comp (Z:=Z) (m:=M) J ext N hZ hM
  refine ⟨hF,?_⟩
  intro a r hr
  let h : (r:ℝ) ≤ U := by exact_mod_cast hr
  have hSimple : ∀ᵐ p ∂(P.prod Q), ∀ t, Function.Injective (Z (p,a) t) := by
    filter_upwards [R.ae_normalized_graph b] with p hp t
    let t' : Icc (0:ℝ) (normalizedHorizon n T) := ⟨t.val,t.property.1,t.property.2.trans hU⟩
    have hOrd := (hp a).2.strictMono t'.val t'.property
    rw [extendDysonWindowPath_of_mem _ _ t'.property] at hOrd
    exact hOrd.injective
  obtain ⟨Z₀,hZ₀,hZE,_⟩ := R.exists_normalizedPrefix_brownianPastFactor hd hSignal (b a) a (h.trans hU)
  let Past := dysonBrownianProductPast (Ω:=Ω) B r
  let H := (Fin (2*n+1) → Iic r → ℝ) × Ω
  let m₀ (v : H) := restrictDysonWindowScalarPath h (m (v.2,a))
  have hm₀ : Measurable m₀ := (measurable_restrictDysonWindowScalarPath h).comp
    (hm.comp (measurable_snd.prodMk measurable_const))
  have hPath : (fun p : Sample => restrictDysonWindowPath h (Z (p,a))) =ᵐ[P.prod Q] Z₀ ∘ Past := by
    filter_upwards [hZE] with p hp
    exact hp
  have hRate : (fun p : Sample => restrictDysonWindowScalarPath h (M (p,a))) =ᵐ[P.prod Q] m₀ ∘ Past :=
    Filter.EventuallyEq.rfl
  obtain ⟨G,hG,hEq⟩ := exists_shortRangeExteriorForce_prefix_pastFactor h J ext N hSimple hZ₀ hm₀
    hPath hRate
  let Fr (p : Sample) := restrictDysonWindowPath h (F (p,a))
  have hFr : Measurable Fr :=
    (measurable_restrictDysonWindowPath h).comp (hF.comp (measurable_id.prodMk measurable_const))
  exact measurable_dysonBrownianProductFiltration_of_pastFactor (B:=B) (r:=r) hFr hG hEq

end DysonPaddedPairWindow
end LevyProbe
