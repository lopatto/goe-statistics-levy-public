module

public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.ShortRangeComparisonEnergyTail
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability for the auxiliary comparison start and Brownian remainder. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- An interval integral with two measurable limits remains jointly
measurable in the parameters of its integrand. -/
theorem measurable_shortRange_variable_intervalIntegral {A : Type*} [MeasurableSpace A]
    (f : A × ℝ → ℝ) (hF : Measurable f) (a b : A → ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun q => ∫ t in a q..b q, f (q,t)) := by
  let L : Set (A × ℝ) := {q | q.2 ∈ Ioc (a q.1) (b q.1)}
  let R : Set (A × ℝ) := {q | q.2 ∈ Ioc (b q.1) (a q.1)}
  have hL : MeasurableSet L := (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hR : MeasurableSet R := (measurableSet_lt (hb.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (ha.comp measurable_fst))
  have hLI : Measurable (fun q => ∫ t, L.indicator f (q,t) ∂volume) :=
    (hF.indicator hL).stronglyMeasurable.integral_prod_right'.measurable
  have hRI : Measurable (fun q => ∫ t, R.indicator f (q,t) ∂volume) :=
    (hF.indicator hR).stronglyMeasurable.integral_prod_right'.measurable
  have hEq : (fun q => ∫ t in a q..b q, f (q,t)) =
      fun q => (∫ t, L.indicator f (q,t) ∂volume) - ∫ t, R.indicator f (q,t) ∂volume := by
    funext q
    change _ = (∫ t, (Ioc (a q) (b q)).indicator (fun t => f (q,t)) t ∂volume) -
      (∫ t, (Ioc (b q) (a q)).indicator (fun t => f (q,t)) t ∂volume)
    rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
    rfl
  rw [hEq]
  exact hLI.sub hRI

/-- The actual cutoff comparison energy drift is jointly Borel in the
starting parameter, observation time, and sample. -/
theorem measurable_shortRangeKernelCauchyComparisonPaths_variableStart
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {start last : ℝ}
    (path : Ω → ShortRangeParticlePath n start last) (hPath : Measurable path)
    (position r : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
    (left right radius : ℕ) (scale amplitude σ : ℝ) (source : Fin n) (origin mesh : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff) {s₀ : ℝ} (h₀ : 0 < s₀) :
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s
    (∀ i, Measurable (fun q : ℝ × ℝ × Ω => (p q.2.1).diff q.1 q.2.2 i)) ∧
    Measurable (fun q : ℝ × ℝ × Ω => (p q.2.1).drift scale σ q.1 q.2.2) := by
  intro p
  let w := shortRangeComparisonKernelWeight path left right radius scale amplitude source
  let W (a : ℝ × Ω) (j : Fin n) := mesh * w a.1 a.2 j
  let p' : ShortRangeComparisonPaths (ℝ × Ω) (Fin n) := {
    weight := fun t a => (p a.1).weight t a.2
    position := fun t a => position t a.2
    amplitudeDrift := fun t a => (p a.1).amplitudeDrift t a.2
    particleDrift := fun t a => r t a.2
    profile := {
      value := fun t a => (p a.1).profile.value t a.2
      timeDeriv := fun t a => (p a.1).profile.timeDeriv t a.2
      grad := fun t a => (p a.1).profile.grad t a.2
      hess := fun t a => (p a.1).profile.hess t a.2 } }
  let obs (q : ℝ × ℝ × Ω) : ℝ × Ω := (q.1,q.2.2)
  have hObs : Measurable obs := measurable_fst.prodMk measurable_snd.snd
  have hW (i : Fin n) : Measurable (fun q : ℝ × Ω => w q.1 q.2 i) :=
    measurable_shortRangeComparisonKernelWeight path hPath left right radius scale amplitude source i
  have hWM (j : Fin n) : Measurable (fun q : ℝ × Ω => W q j) := (hW j).const_mul mesh
  have hShift : Measurable (fun q : ℝ × ℝ × Ω => q.1 - q.2.1) := measurable_fst.sub measurable_snd.fst
  have hFields (m k : ℕ) (i : Fin n) :
      Measurable (fun q : ℝ × ℝ × Ω =>
        truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
          (fun ω j => mesh * w q.2.1 ω j) density cutoff s₀ s₀ q.2.1 m k q.1 q.2.2 (position q.1 q.2.2 i)) := by
    have hF := measurable_truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
      W (fun j _ => hWM j) hDensity hCutoff h₀ (s₀ := s₀) (s₁ := 0) m k
    have h := hF.comp (hShift.prodMk (measurable_snd.prodMk ((hPosition i).comp hObs)))
    unfold Function.comp at h
    unfold truncatedCauchyComparisonMixedPartial at h ⊢
    simpa only [sub_zero,W] using h
  have hD (i : Fin n) : Measurable (fun q : ℝ × ℝ × Ω => p'.diff q.1 q.2 i) :=
    ((hW i).comp hObs).sub (hFields 0 0 i)
  have hA (i : Fin n) : Measurable (fun q : ℝ × ℝ × Ω => p'.amplitudeDrift q.1 q.2 i) :=
    (measurable_shortRangeComparisonKernelAmplitudeDrift path hPath position r (p 0).profile hPosition
      left right radius scale amplitude source i).comp hObs
  exact ⟨hD,p'.measurable_drift hD (hFields 1 0) (hFields 0 1) (hFields 0 2) hA
    (fun i => (hParticle i).comp hObs)⟩

private theorem measurable_shortRangeComparisonEnergyRemainder_variableStart
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (d : ℝ → ℝ → Ω → ι → ℝ) (v : ℝ → ℝ → Ω → ℝ)
    (hD : ∀ i, Measurable (fun q : ℝ × ℝ × Ω => d q.2.1 q.1 q.2.2 i))
    (hR : Measurable (fun q : ℝ × ℝ × Ω => v q.2.1 q.1 q.2.2)) (scale b : ℝ) :
    Measurable (fun q : ℝ × Ω => shortRangeComparisonEnergyRemainder scale q.1 (d q.1) (v q.1) q.2 b) := by
  let f (q : (ℝ × Ω) × ℝ) := v q.1.1 q.2 q.1.2
  have hf : Measurable f := hR.comp (measurable_snd.prodMk measurable_fst)
  have hI : Measurable (fun q : ℝ × Ω => ∫ t in q.1..b, v q.1 t q.2) :=
    measurable_shortRange_variable_intervalIntegral f hf Prod.fst (fun _ => b) measurable_fst measurable_const
  have hB : Measurable (fun q : ℝ × Ω => scale * (∑ i, (d q.1 b q.2 i)^2)) :=
    (Finset.measurable_sum _ fun i _ => ((hD i).comp (measurable_const.prodMk measurable_id)).pow_const 2).const_mul scale
  have hA : Measurable (fun q : ℝ × Ω => scale * (∑ i, (d q.1 q.1 q.2 i)^2)) :=
    (Finset.measurable_sum _ fun i _ => ((hD i).comp (measurable_fst.prodMk measurable_id)).pow_const 2).const_mul scale
  exact (hB.sub hA).sub hI

/-- The two-time concentration estimate can be integrated over a
measurable auxiliary starting parameter by using this fixed-endpoint
jointly measurable remainder. -/
theorem measurable_shortRangeKernelCauchyComparisonRemainder_variableStart
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {start last : ℝ}
    (path : Ω → ShortRangeParticlePath n start last) (hPath : Measurable path)
    (position r : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
    (left right radius : ℕ) (scale amplitude σ : ℝ) (source : Fin n) (origin mesh : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff) {s₀ : ℝ} (h₀ : 0 < s₀) (b : ℝ) :
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s
    Measurable (fun q : ℝ × Ω => shortRangeComparisonEnergyRemainder scale q.1 (p q.1).diff
      ((p q.1).drift scale σ) q.2 b) := by
  intro p
  obtain ⟨hD,hR⟩ := measurable_shortRangeKernelCauchyComparisonPaths_variableStart path hPath position r hPosition
    hParticle left right radius scale amplitude σ source origin mesh hDensity hCutoff h₀
  exact measurable_shortRangeComparisonEnergyRemainder_variableStart
    (fun s => (p s).diff) (fun s => (p s).drift scale σ) hD hR scale b

end LevyProbe
