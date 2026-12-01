module

public import Gaussian.ShortRangeParticleKernelMap
public import Gaussian.TruncatedCauchyFiniteGridSmoothing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! Jointly measurable initial and averaged errors for the homogenization argument. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators NNReal Matrix

namespace LevyProbe

variable {n : ℕ} {a b : ℝ}

/-- Evaluating a compact particle path at a real time, clipped to its interval. -/
def shortRangeParticleEval (hab : a ≤ b) (p : ShortRangeParticlePath n a b × ℝ) : Fin n → ℝ :=
  p.1 (projIcc a b hab p.2)

theorem continuous_shortRangeParticleEval (hab : a ≤ b) :
    Continuous (shortRangeParticleEval (n := n) hab) := by
  have hProj : Continuous (projIcc a b hab) := continuous_projIcc
  exact continuous_eval.comp (continuous_fst.prodMk (hProj.comp continuous_snd))

theorem shortRangeParticleEval_apply_of_mem (hab : a ≤ b) (x : ShortRangeParticlePath n a b) {t : ℝ}
    (ht : t ∈ Icc a b) : shortRangeParticleEval hab (x,t) = x ⟨t,ht⟩ := by
  rw [shortRangeParticleEval, projIcc_of_mem _ ht]

/-- The measurable kernel has the expected terminal-time continuity
for each fixed path and starting time. -/
theorem continuousOn_shortRangeMeasurableParticleKernel_end (left right radius : ℕ)
    {scale : ℝ} (hScale : 0 ≤ scale) (x : ShortRangeParticlePath n a b) {start : ℝ} (hs : start ∈ Icc a b)
    (i j : Fin n) : ContinuousOn
      (fun t => shortRangeMeasurableParticleKernel left right radius scale i j (x,(start,t))) (Icc start b) := by
  let A := shortRangeParticleRatePath left right radius scale x
  let P (t : ℝ) : ShortRangeRatePath (Fin n) a b × (ℝ×ℝ) := (A,(start,t))
  have hA : A ∈ shortRangeRatePathAdmissible (Fin n) a b :=
    shortRangeParticleRatePath_mem_admissible left right radius hScale x
  have hP : Continuous P := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hT (t : ℝ) (ht : t ∈ Icc start b) : (start,t) ∈ shortRangeTimeTriangle a b := ⟨hs.1,ht.1,ht.2⟩
  have hC := (continuousOn_shortRangeRatePathKernel i j).comp hP.continuousOn
    (fun t ht => show P t ∈ shortRangeRatePathAdmissible (Fin n) a b ×ˢ shortRangeTimeTriangle a b from ⟨hA,hT t ht⟩)
  exact hC.congr (fun t ht => shortRangeMeasurableParticleKernel_apply left right radius hScale x (hT t ht) i j)

/-- `universalityperturbation2`: the counting-normalized square error
at an auxiliary smoothing start. It uses the actual cutoff point-source
kernel column with its chosen weight, as in LSY v4 (3.174). -/
def shortRangeInitialComparisonEnergy (hab : a ≤ b) (left right radius : ℕ) (rateScale count : ℝ)
    (time density cutoff : ℝ≥0) (origin mesh kernelStart : ℝ) (source : Fin n)
    (p : ℝ × ShortRangeParticlePath n a b) : ℝ :=
  let w (i : Fin n) := count * shortRangeMeasurableParticleKernel left right radius rateScale i source
    (p.2,(kernelStart,p.1))
  let z := shortRangeParticleEval hab (p.2,p.1)
  count⁻¹ * ∑ i, (w i - truncatedCauchyGridSmoothing time density cutoff origin mesh w (z i))^2

theorem measurable_shortRangeInitialComparisonEnergy (hab : a ≤ b) (left right radius : ℕ) (rateScale count : ℝ)
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (origin mesh kernelStart : ℝ) (source : Fin n) :
    Measurable (shortRangeInitialComparisonEnergy hab left right radius rateScale count time density cutoff
      origin mesh kernelStart source) := by
  let w (i : Fin n) (p : ℝ × ShortRangeParticlePath n a b) :=
    count * shortRangeMeasurableParticleKernel left right radius rateScale i source (p.2,(kernelStart,p.1))
  let z (i : Fin n) (p : ℝ × ShortRangeParticlePath n a b) := shortRangeParticleEval hab (p.2,p.1) i
  let q := truncatedCauchyLebesgueDensity time density cutoff
  have hW (i : Fin n) : Measurable (w i) :=
    ((measurable_shortRangeMeasurableParticleKernel left right radius rateScale i source).comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).const_mul count
  have hZ (i : Fin n) : Measurable (z i) :=
    (measurable_pi_apply i).comp ((continuous_shortRangeParticleEval hab).measurable.comp measurable_swap)
  have hQ : Measurable q := (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff).continuous.measurable
  have hF (i : Fin n) : Measurable (fun p : ℝ × ShortRangeParticlePath n a b =>
      truncatedCauchyGridSmoothing time density cutoff origin mesh (fun j => w j p) (z i p)) := by
    unfold truncatedCauchyGridSmoothing truncatedCauchyFiniteSmoothing
    exact Finset.measurable_sum _ fun j _ =>
      ((hW j).const_mul mesh).mul (hQ.comp ((hZ i).sub_const (flatParticleGrid origin mesh j)))
  unfold shortRangeInitialComparisonEnergy
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun i _ => ((hW i).sub (hF i)).pow_const 2

/-- `universalityperturbation2`: the averaged error independently of the
auxiliary starting time is measurable on the compact particle-path space. -/
theorem measurable_shortRangeAveragedProfileError (left right radius : ℕ) (rateScale start u v : ℝ)
    (row column : Fin n) (profile : ℝ → ℝ) (hProfile : Measurable profile) :
    Measurable (fun x : ShortRangeParticlePath n a b =>
      (∫ t in u..v, (shortRangeMeasurableParticleKernel left right radius rateScale row column (x,(start,t)) - profile t)^2)
        / (v-u)) := by
  let f (p : ShortRangeParticlePath n a b × ℝ) :=
    (shortRangeMeasurableParticleKernel left right radius rateScale row column (p.1,(start,p.2)) - profile p.2)^2
  have hK : Measurable (fun p : ShortRangeParticlePath n a b × ℝ =>
      shortRangeMeasurableParticleKernel left right radius rateScale row column (p.1,(start,p.2))) :=
    (measurable_shortRangeMeasurableParticleKernel left right radius rateScale row column).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hf : StronglyMeasurable f := ((hK.sub (hProfile.comp measurable_snd)).pow_const 2).stronglyMeasurable
  have hInt : Measurable (fun x : ShortRangeParticlePath n a b => ∫ t in u..v, f (x,t)) := by
    unfold intervalIntegral
    exact (hf.integral_prod_right' (ν := volume.restrict (Ioc u v))).measurable.sub
      (hf.integral_prod_right' (ν := volume.restrict (Ioc v u))).measurable
  exact hInt.div_const _

end LevyProbe
