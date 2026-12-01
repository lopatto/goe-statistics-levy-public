module

public import Gaussian.DysonPaddedTraceTrack
public import Gaussian.DysonPaddedShortenedForcing
public import Gaussian.DysonWindowInitialContraction

/-! The same actual padded full graph on any shorter normalized time window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- Each of the two exact padded starting arrays is Borel and depends on
the given native observation before any Brownian samples are read. -/
theorem measurable_normalizedStartPair (hd : ∀ k, Measurable (d k)) (e : Bool → ℝ) (k : Bool) :
    Measurable (normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e k :
      Ω × DysonPaddedBrownianSamples n → Fin (2*n+1) → ℝ) := by
  let f (p : Ω × DysonPaddedBrownianSamples n) := dysonPaddedStart (center k)
    (dysonPaddedAdaptiveOuter outer (d k p.1)) gap (d k p.1)
  have hf : Measurable f :=
    (continuous_dysonPaddedAdaptiveStart (center k) outer gap).measurable.comp ((hd k).comp measurable_fst)
  change Measurable (fun p : Ω × DysonPaddedBrownianSamples n => dysonPaddedEnergyScale n •
    (fun i => f p i-e k))
  have hD (i : Fin (2*n+1)) : Measurable (fun p : Ω × DysonPaddedBrownianSamples n => f p i-e k) :=
    ((measurable_pi_apply i).comp hf).sub measurable_const
  exact (show Measurable (fun _ : Ω × DysonPaddedBrownianSamples n => dysonPaddedEnergyScale n)
    from measurable_const).smul (Measurable.of_eval hD)

/-- Restriction preserves the exact affine initial arrays, the common
normalized signal and simultaneous full graph. On each sample of that event
the whole compact path is continuous in the interpolation label. -/
theorem ae_normalizedFullPrefix (R : DysonPaddedPairWindow P Q T center outer gap d)
    (e : Bool → ℝ) {U : ℝ} (hU : 0 ≤ U) (hUT : U ≤ normalizedHorizon n T) :
    let A := Icc (0:ℝ) 1
    let b (α : A) := -dysonPaddedEnergyScale n*(α.val*e true+(1-α.val)*e false)
    let x := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e true
    let y := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e false
    let C (p : Ω × DysonPaddedBrownianSamples n) := restrictDysonWindowPath hUT (R.normalizedSignal p.2)
    let Z (p : (Ω × DysonPaddedBrownianSamples n) × A) :=
      restrictDysonWindowPath hUT (R.normalizedPath (b p.2) p.2 p.1)
    ∀ᵐ p ∂(P.prod Q), Continuous (fun a => Z (p,a)) ∧ ∀ a : A,
      ((dysonInterpolateInitial a.val (x p) (y p),C p),Z (p,a)) ∈
        dysonWindowSolutionGraph (2*n+1) hU := by
  intro A b x y C Z
  filter_upwards [R.ae_normalized_graph b] with p hp
  have hGraph (a : A) :
      ((dysonInterpolateInitial a.val (x p) (y p),C p),Z (p,a)) ∈
        dysonWindowSolutionGraph (2*n+1) hU := by
    have hStart : normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) (b a) a p =
        dysonInterpolateInitial a.val (x p) (y p) :=
      normalizedStart_eq_affineCenteredInputs e a p
    have h := restrict_dysonWindowSolutionGraph hU hUT (hp a)
    rw [hStart] at h
    exact h
  refine ⟨?_,hGraph⟩
  let fn (a : (Set.univ : Set A)) := Z (p,a.val)
  have hLip := lipschitzWith_dysonWindowPath_of_interpolate hU (Z:=fn) (fun a => hGraph a.val)
  let liftA (a : A) : (Set.univ : Set A) := ⟨a, trivial⟩
  have hLift : Continuous liftA := continuous_id.subtype_mk (fun a => Set.mem_univ a)
  change Continuous (fn ∘ liftA)
  exact hLip.continuous.comp hLift

end DysonPaddedPairWindow
end LevyProbe
