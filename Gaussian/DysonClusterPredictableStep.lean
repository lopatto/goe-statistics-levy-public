module

public import Gaussian.DysonClusterGridNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Safe one-step expectations for the stopped radial test with exact Brownian variance. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

/-- The safe increment has a lower expected bound with only the two absolute
error integrals. The generator itself is nonnegative on the safe prefix. -/
theorem integral_dysonCluster_indicator_sub_ge_of_step
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} (G : Set Ω) (hG : MeasurableSet G)
    (X Y B D r : Ω → ι → ℝ) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {v : ℝ≥0} {h : ℝ} (hh : 0 ≤ h)
    (hB : HasLaw B (Measure.pi fun _ : ι => gaussianReal 0 (v*⟨h,hh⟩)) P)
    (hInd : IndepFun (fun w => (G.indicator (fun _ : Ω => (1:ℝ)) w,G.indicator X w)) B P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (h₀ : ∀ u, |f u| ≤ M) (h₁ : ∀ u, |deriv f u| ≤ M)
    (h₂ : ∀ u, |deriv (deriv f) u| ≤ M)
    (hSafe : ∀ᵐ w ∂P, w ∈ G → ‖X w‖ ≤ K ∧
      0 ≤ dysonClusterTestGenerator f (v:ℝ) (X w) (r w))
    (hPath : ∀ᵐ w ∂P, Y w = X w+B w+D w) :
    let T := G.indicator (fun w => dysonClusterTaylorRemainder f (X w) (B w) (D w))
    let R := G.indicator (fun w => dysonClusterDriftRectangle f h (X w) (D w) (r w))
    Integrable T P → Integrable R P →
    -(∫ w, |T w| ∂P)-(∫ w, |R w| ∂P) ≤
      ∫ w, G.indicator (fun w => f (dysonClusterRadiusSq (Y w))-f (dysonClusterRadiusSq (X w))) w ∂P := by
  intro T R hT hR
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Z (w : Ω) := (G.indicator (fun _ : Ω => (1:ℝ)) w,G.indicator X w)
  have hZm : AEMeasurable Z P :=
    (aemeasurable_const.indicator hG).prodMk (hX.indicator hG)
  have hZb : ∀ᵐ w ∂P, ‖(Z w).2‖ ≤ K := by
    filter_upwards [hSafe] with w hw
    change ‖G.indicator X w‖ ≤ K
    by_cases hw' : w ∈ G
    · rw [indicator_of_mem hw' _]
      exact (hw hw').1
    · rw [indicator_of_notMem hw' _,norm_zero]
      exact hK
  have hZa : ∀ᵐ w ∂P, |(Z w).1| ≤ 1 := ae_of_all _ fun w => by
    change |G.indicator (fun _ : Ω => (1:ℝ)) w| ≤ 1
    by_cases h : w ∈ G <;> simp [h]
  let J := G.indicator (fun w => dysonClusterTestNoise f ((v:ℝ)*h) (X w) (B w))
  obtain ⟨hJ,hJ₀⟩ := integrable_integral_predictable_dysonClusterTestNoise_eq_zero
    hB hZm hInd hf hM hK zero_le_one h₁ h₂ Prod.snd Prod.fst measurable_snd measurable_fst hZb hZa
  have hJeq : (fun w => (Z w).1*dysonClusterTestNoise f ((v:ℝ)*h) (Z w).2 (B w)) = J := by
    funext w
    by_cases h : w ∈ G <;> simp [Z,J,h]
  change Integrable (fun w => (Z w).1*dysonClusterTestNoise f ((v:ℝ)*h) (Z w).2 (B w)) P at hJ
  change (∫ w, (Z w).1*dysonClusterTestNoise f ((v:ℝ)*h) (Z w).2 (B w) ∂P) = 0 at hJ₀
  rw [hJeq] at hJ hJ₀
  let F := G.indicator (fun w => f (dysonClusterRadiusSq (Y w))-f (dysonClusterRadiusSq (X w)))
  let A := G.indicator (fun w => h*dysonClusterTestGenerator f (v:ℝ) (X w) (r w))
  have hI (W : Ω → ι → ℝ) (hW : AEMeasurable W P) :
      Integrable (fun w => f (dysonClusterRadiusSq (W w))) P := Integrable.of_bound
    (hf.continuous.measurable.comp_aemeasurable
      (continuous_dysonClusterRadiusSq.measurable.comp_aemeasurable hW)).aestronglyMeasurable M
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact h₀ _)
  have hFI : Integrable F P := ((hI Y hY).sub (hI X hX)).indicator hG
  have hEq : ∀ᵐ w ∂P, F w = J w+A w+T w+R w := by
    filter_upwards [hPath] with w hw
    by_cases hg : w ∈ G
    · simp only [F,J,A,T,R,indicator_of_mem hg,hw]
      exact dysonClusterTest_step_eq f (v:ℝ) h (X w) (B w) (D w) (r w)
    · simp only [F,J,A,T,R,indicator_of_notMem hg,add_zero]
  have hAInt : Integrable A P := by
    have he : ∀ᵐ w ∂P, F w-J w-T w-R w = A w := hEq.mono fun w hw => by linarith only [hw]
    exact (((hFI.sub hJ).sub hT).sub hR).congr he
  have hA₀ : 0 ≤ᵐ[P] A := by
    filter_upwards [hSafe] with w hw
    by_cases h : w ∈ G
    · rw [show A w = _ from indicator_of_mem h _]
      exact mul_nonneg hh (hw h).2
    · change (0:ℝ) ≤ A w
      rw [show A w = 0 from indicator_of_notMem h _]
  have hEqI := integral_congr_ae hEq
  have hJA : Integrable (fun w => J w+A w) P := hJ.add hAInt
  have hJAT : Integrable (fun w => J w+A w+T w) P := hJA.add hT
  rw [integral_add hJAT hR,integral_add hJA hT,integral_add hJ hAInt,hJ₀,zero_add] at hEqI
  have hLower {u : Ω → ℝ} (hU : Integrable u P) : -(∫ w, |u w| ∂P) ≤ ∫ w, u w ∂P := by
    rw [← integral_neg]
    exact integral_mono hU.abs.neg hU (fun w => neg_abs_le _)
  change _ ≤ ∫ w, F w ∂P
  linarith only [hEqI,integral_nonneg_of_ae hA₀,hLower hT,hLower hR]

end LevyProbe
