module

public import Gaussian.DysonClusterGaussianMoments
import Mathlib.Tactic.Positivity

/-! Restriction and normalization of a fresh product-Gaussian increment to a cluster. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Restricting to distinct ambient coordinates preserves the independent
Gaussian law and scales their common variance by the square of the multiplier. -/
theorem hasLaw_centeredGaussianVec_restrict_scale {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype κ] {P : Measure Ω}
    {X : Ω → κ → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (Measure.pi fun _ : κ => gaussianReal 0 v) P)
    (e : ι ↪ κ) (σ : ℝ) :
    HasLaw (fun w i => σ*X w (e i))
      (Measure.pi fun _ : ι => gaussianReal 0 ⟨σ^2*(v:ℝ),by positivity⟩) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hCoord (k : κ) := hasLaw_centeredGaussianVec_eval hX k
  have hI : iIndepFun (fun k w => X w k) P := (iIndepFun_iff_hasLaw_pi_pi hCoord).mpr hX
  let m (x : ℝ) := σ*x
  have hm : Measurable m := measurable_id.const_mul σ
  have hmLaw : HasLaw m (gaussianReal 0 ⟨σ^2*(v:ℝ),by positivity⟩) (gaussianReal 0 v) := by
    refine ⟨hm.aemeasurable,?_⟩
    rw [show m = (fun x => σ*x) from rfl,gaussianReal_map_const_mul,mul_zero]
    rfl
  have hIc := (hI.precomp e.injective).comp (fun _ => m) (fun _ => hm)
  exact hIc.hasLaw_pi fun i => hmLaw.comp (hCoord (e i))

/-- Deterministic projection and scaling of future increments preserve
independence from every measurable function of the past. -/
theorem indepFun_centeredGaussianVec_restrict_scale {Ω S U ι κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace U] [Fintype ι] [Fintype κ]
    {P : Measure Ω} {Past : Ω → S} {X : Ω → κ → ℝ}
    (hInd : IndepFun Past X P) (f : S → U) (hf : Measurable f) (e : ι ↪ κ) (σ : ℝ) :
    IndepFun (f ∘ Past) (fun w i => σ*X w (e i)) P := by
  let q (x : κ → ℝ) (i : ι) := σ*x (e i)
  have hq : Measurable q := Measurable.of_eval fun i => by
    change Measurable (fun x : κ → ℝ => σ*x (e i))
    have he : Measurable (fun x : κ → ℝ => x (e i)) := measurable_pi_apply (e i)
    exact measurable_const.mul he
  exact hInd.comp hf hq

end LevyProbe
