module

public import Gaussian.DysonPaddedNormalizedWindow
public import Gaussian.DysonSolutionPrefix

/-! Joint Borel paths and causal compact prefixes of the normalized padded interpolation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- The normalized common signal is a measurable compact-path variable. -/
theorem measurable_normalizedSignal (R : DysonPaddedPairWindow P Q T center outer gap d) :
    Measurable R.normalizedSignal :=
  (dysonWindowDilation (dysonPaddedEnergyScale n) (dysonPaddedEnergyScale_pos n)).continuous.measurable.comp
    R.signal_measurable

/-- The uncompressed rank interpolation is jointly Borel in the label
and the native starting arrays. -/
theorem measurable_paddedPairStart_joint (hd : ∀ b, Measurable (d b)) :
    Measurable (fun p : Icc (0:ℝ) 1 × (Ω × DysonPaddedBrownianSamples n) =>
      dysonPaddedPairStart center outer gap (fun k => d k p.2.1) p.1.val) := by
  let J := Icc (0:ℝ) 1
  let Ω' := J × (Ω × DysonPaddedBrownianSamples n)
  let f (b : Bool) (p : Ω') := dysonPaddedStart (center b)
    (dysonPaddedAdaptiveOuter outer (d b p.2.1)) gap (d b p.2.1)
  have hF (b : Bool) : Measurable (f b) :=
    (continuous_dysonPaddedAdaptiveStart (center b) outer gap).measurable.comp
      ((hd b).comp (measurable_fst.comp measurable_snd))
  have hA : Measurable (fun p : Ω' => p.1.val) := measurable_subtype_coe.comp measurable_fst
  apply Measurable.of_eval
  intro j
  change Measurable (fun p : Ω' => p.1.val*f true p j+(1-p.1.val)*f false p j)
  exact (hA.mul ((measurable_pi_apply j).comp (hF true))).add
    ((measurable_const.sub hA).mul ((measurable_pi_apply j).comp (hF false)))

/-- The path is jointly Borel in its label, both initial arrays, and
the Brownian carrier; the centering may be any Borel function of the label. -/
theorem measurable_normalizedPath_joint (R : DysonPaddedPairWindow P Q T center outer gap d)
    (hd : ∀ b, Measurable (d b)) {b : Icc (0:ℝ) 1 → ℝ} (hb : Measurable b) :
    Measurable (fun p : Icc (0:ℝ) 1 × (Ω × DysonPaddedBrownianSamples n) =>
      R.normalizedPath (b p.1) p.1 p.2) := by
  let J := Icc (0:ℝ) 1
  let Ω' := J × (Ω × DysonPaddedBrownianSamples n)
  let F (p : Ω') := R.paddedPath p.1 p.2
  obtain ⟨S,hS,hSelect⟩ := R.padded_selector
  have hF : Measurable F := by
    let pair (p : Ω') := (dysonPaddedPairStart center outer gap (fun k => d k p.2.1) p.1.val,
        R.signal p.2.2)
    have hPair : Measurable pair := (measurable_paddedPairStart_joint hd).prodMk
      (R.signal_measurable.comp (measurable_snd.comp measurable_snd))
    have hEq : F = S ∘ pair := funext fun p => hSelect p.1 p.2
    rw [hEq]
    exact hS.comp hPair
  let G (p : Ω') := dysonWindowDilation (dysonPaddedEnergyScale n) (dysonPaddedEnergyScale_pos n) (F p)
  have hG : Measurable G := (dysonWindowDilation _ _).continuous.measurable.comp hF
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro i
  change Measurable (fun p : Ω' => G p t i+b p.1)
  exact ((measurable_pi_apply i).comp ((ContinuousMap.measurable_eval t).comp hG)).add
    (hb.comp measurable_fst)

/-- The same measurable causal selector recovers the entire prefix
of every normalized label path, using only its start and signal prefix. -/
theorem exists_normalizedPrefix_pastFactor (R : DysonPaddedPairWindow P Q T center outer gap d)
    (b : Icc (0:ℝ) 1 → ℝ) {U : ℝ} (hU : 0 ≤ U) (hUT : U ≤ normalizedHorizon n T) :
    ∃ F : (Fin (2*n+1) → ℝ) × DysonWindowPath (2*n+1) U → DysonWindowPath (2*n+1) U,
      Measurable F ∧
      ∀ᵐ p ∂(P.prod Q), ∀ α,
        restrictDysonWindowPath hUT (R.normalizedPath (b α) α p) =
          F (normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) (b α) α p,
            restrictDysonWindowPath hUT (R.normalizedSignal p.2)) := by
  obtain ⟨F,hF,hPrefix⟩ := exists_dysonWindowSolution_of_prefix (n:=2*n+1) hU
  refine ⟨F,hF,?_⟩
  filter_upwards [R.ae_normalized_graph b] with p hp
  intro α
  exact hPrefix hUT (hp α)

end DysonPaddedPairWindow
end LevyProbe
