module

public import Gaussian.DysonClusterRemainderEnvelope
public import Gaussian.DysonClusterContinuity
import Mathlib.Tactic.Ring

/-! The predictable cluster Taylor remainder is integrable with expectation of order h^(3/2). -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- Error after removing the order-one and order-two terms of the cluster radius step. -/
def dysonClusterTaylorRemainder (f : ℝ → ℝ) (x b d : ι → ℝ) : ℝ :=
  let R := dysonClusterRadiusSq x
  let R' := dysonClusterRadiusSq (x+b+d)
  let L := 2*dysonClusterCenteredDot x b
  let V := dysonClusterRadiusSq b
  let D := 2*dysonClusterCenteredDot x d
  f R'-f R-deriv f R*(L+V+D)-deriv (deriv f) R*L^2/2

private theorem aemeasurable_dysonClusterTaylorRemainder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {X B D : Ω → ι → ℝ}
    (hX : AEMeasurable X P) (hB : AEMeasurable B P) (hD : AEMeasurable D P) :
    AEMeasurable (fun w => dysonClusterTaylorRemainder f (X w) (B w) (D w)) P := by
  have hf₁ : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf₂ := (ContDiff.deriv' (show ContDiff ℝ (2+1) f from hf)).continuous_deriv (by norm_num)
  have hR := continuous_dysonClusterRadiusSq.measurable.comp_aemeasurable hX
  have hR' := continuous_dysonClusterRadiusSq.measurable.comp_aemeasurable ((hX.add hB).add hD)
  have hTwo : AEMeasurable (fun _ : Ω => (2:ℝ)) P := aemeasurable_const
  have hL := hTwo.mul (continuous_dysonClusterCenteredDot.measurable.comp_aemeasurable (hX.prodMk hB))
  have hV := continuous_dysonClusterRadiusSq.measurable.comp_aemeasurable hB
  have hD' := hTwo.mul (continuous_dysonClusterCenteredDot.measurable.comp_aemeasurable (hX.prodMk hD))
  exact (((hf.continuous.measurable.comp_aemeasurable hR').sub
    (hf.continuous.measurable.comp_aemeasurable hR)).sub
      ((hf₁.measurable.comp_aemeasurable hR).mul ((hL.add hV).add hD'))).sub
        (((hf₂.measurable.comp_aemeasurable hR).mul (hL.pow_const 2)).div_const 2)

/-- A deterministic constant works for every step on a safe prefix, while
outside the safe event the Taylor remainder is set to zero. -/
theorem exists_integrable_dysonClusterTaylorRemainder_le {Ω : Type*}
    [MeasurableSpace Ω] [Nonempty ι] {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {M K J : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (h₁ : ∀ x, |deriv f x| ≤ M) (h₂ : ∀ x, |deriv (deriv f) x| ≤ M)
    (h₃ : ∀ x, |iteratedDeriv 3 f x| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {v : ℝ≥0}, v ≤ 1 →
      ∀ (X B D : Ω → ι → ℝ) (G : Set Ω), MeasurableSet G →
      AEMeasurable X P → AEMeasurable D P →
      HasLaw B (Measure.pi fun _ : ι => gaussianReal 0 v) P →
      (∀ᵐ w ∂P, w ∈ G → ‖X w‖ ≤ K) → (∀ᵐ w ∂P, ‖D w‖ ≤ J*(v:ℝ)) →
      let e := G.indicator (fun w => dysonClusterTaylorRemainder f (X w) (B w) (D w))
      Integrable e P ∧ (∫ w, |e w| ∂P) ≤ C*(Real.sqrt (v:ℝ))^3 := by
  obtain ⟨C₀,hC₀,hMom⟩ := exists_cluster_gaussian_drift_moments_le (Ω := Ω) (ι := ι) hJ
  let A := 4*(Fintype.card ι:ℝ)*(K+1)
  let C := M*(A^3+A^2+A)
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*((4+2*J)*C₀),by positivity,?_⟩
  intro P v hv X B D G hG hX hD hB hBound hDrift e
  let u := Real.sqrt (v:ℝ)
  let p (w : Ω) := ‖B w‖+‖D w‖
  let d (w : Ω) := ‖D w‖
  let E (w : Ω) := dysonClusterStepErrorEnvelope (p w) (d w)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv' : (v:ℝ) ≤ 1 := hv
  have hu₁ : u ≤ 1 := by simpa only [u, Real.sqrt_one] using Real.sqrt_le_sqrt hv'
  have hu₂ : u^2 = (v:ℝ) := Real.sq_sqrt v.coe_nonneg
  have hp (w : Ω) : 0 ≤ p w := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd (w : Ω) : 0 ≤ d w := norm_nonneg _
  have hE₀ (w : Ω) : 0 ≤ E w := dysonClusterStepErrorEnvelope_nonneg (hp w) (hd w)
  have hDrift' : ∀ᵐ w ∂P, 0 ≤ d w ∧ d w ≤ J*u^2 := by
    rw [hu₂]
    exact hDrift.mono fun w hw => ⟨hd w,hw⟩
  obtain ⟨hIntE,hIE⟩ := integral_dysonClusterStepErrorEnvelope_le p d
    hu hu₁ hC₀ hJ (ae_of_all _ hp) hDrift' hD.norm (hMom hv B D hB hD hDrift)
  have he : AEMeasurable e P := (aemeasurable_dysonClusterTaylorRemainder hf hX hB.aemeasurable hD).indicator hG
  have hDom : ∀ᵐ w ∂P, |e w| ≤ C*E w := by
    filter_upwards [hBound] with w hw
    by_cases h : w ∈ G
    · rw [show e w = _ from indicator_of_mem h _]
      exact abs_sub_dysonCluster_radius_taylorStep_le_envelope hf hM hK h₁ h₂ h₃
        (X w) (B w) (D w) (hw h)
    · rw [show e w = 0 from indicator_of_notMem h _,abs_zero]
      exact mul_nonneg hC (hE₀ w)
  have heInt : Integrable e P := (hIntE.const_mul C).mono' he.aestronglyMeasurable
    (hDom.mono fun _ hw => by simpa only [Real.norm_eq_abs] using hw)
  refine ⟨heInt,(integral_mono_ae heInt.abs (hIntE.const_mul C) hDom).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hIE hC).trans_eq (by ring)

end LevyProbe
