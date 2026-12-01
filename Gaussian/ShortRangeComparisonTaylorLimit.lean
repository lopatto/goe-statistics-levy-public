module

public import Gaussian.ShortRangeComparisonPaths
public import Gaussian.ShortRangeIntegratedGridResidual
public import Gaussian.ShortRangeQuadraticGridLimit
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! The Taylor part of the normalized energy mesh error vanishes on bounded paths. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- Fixed-endpoint time integration preserves measurability of a joint observable. -/
theorem measurable_shortRangeTimeIntegral_of_joint {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ → Ω → ℝ) (hF : Measurable (fun q : ℝ × Ω => f q.1 q.2)) {s t : ℝ} (hst : s ≤ t) :
    Measurable (fun ω => ∫ u in s..t, f u ω) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  exact (((hF.comp measurable_swap).stronglyMeasurable).integral_prod_right'
    (ν := volume.restrict (Ioc s t))).measurable

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- An indicator on the bounded good event extends continuous bounded
finite-variation drifts to every sample. This extension only dominates
Taylor errors and does not change the original predictable observations. -/
theorem tendsto_measure_good_shortRangeComparisonTaylorError_gt_zero_of_bounded
    {P : Measure Ω} [IsProbabilityMeasure P] (p : ShortRangeComparisonPaths Ω ι)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsPreBrownianReal (B i) P) (σ : ℝ)
    {a b : ℝ≥0} (hab : a ≤ b) (nodes : ℕ → ℕ → ℝ≥0) (steps : ℕ → ℕ)
    (hNodes : ∀ m, Monotone (nodes m)) (hLeft : ∀ m, nodes m 0 = a) (hRight : ∀ m, nodes m (steps m) = b)
    (mesh : ℕ → ℝ) (hMeshZero : Tendsto mesh atTop (𝓝 0))
    (hMesh : ∀ m j, j < steps m → (nodes m (j+1):ℝ)-nodes m j ≤ mesh m)
    (good : Set Ω) (hGood : MeasurableSet good) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε)
    (hEq : ∀ ω ∈ good, p.IntegratedOn B σ a b ω)
    (hProfile : ∀ ω ∈ good, ShortRangeComparisonProfileTaylorOn p.profile a b M ω)
    (hDiff : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i, |p.diff t ω i| ≤ M)
    (hAmplitude : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i, |p.amplitudeDrift t ω i| ≤ M)
    (hParticle : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i, |p.particleDrift t ω i| ≤ M)
    (hAmplitudeCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc (a:ℝ) b))
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.particleDrift t ω i) (Icc (a:ℝ) b))
    (hAmplitudeMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i))
    (hParticleMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.particleDrift q.1 q.2 i)) :
    Tendsto (fun m => P (good ∩ {ω | ε < ∑ j ∈ Finset.range (steps m), ∑ i,
      p.cellError σ (nodes m j) (nodes m (j+1)) (B i (nodes m (j+1)) ω-B i (nodes m j) ω) ω i}))
      atTop (𝓝 0) := by
  let restrictPath (f : ℝ → Ω → ι → ℝ) (i : ι) (t : ℝ) := good.indicator (fun ω => f t ω i)
  let d := restrictPath p.amplitudeDrift
  let r := restrictPath p.particleDrift
  let Δ (m j : ℕ) : ℝ := (nodes m (j+1):ℝ)-nodes m j
  let noise (i : ι) (m j : ℕ) (ω : Ω) := B i (nodes m (j+1)) ω-B i (nodes m j) ω
  let V (i : ι) (m j : ℕ) (ω : Ω) := ∫ t in (nodes m j:ℝ)..(nodes m (j+1):ℝ), d i t ω
  let A (i : ι) (m j : ℕ) (ω : Ω) := ∫ t in (nodes m j:ℝ)..(nodes m (j+1):ℝ), r i t ω
  let R (i : ι) (m j : ℕ) (ω : Ω) := shortRangeWeightedStepResidual (Δ m j) (V i m j ω)
    (d i (nodes m j) ω) (σ*noise i m j ω) (A i m j ω) (r i (nodes m j) ω)
  let K := 2*M^2+2*(2*M+M^2)^2
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hK : 0 ≤ K := by unfold K; positivity
  have hRestrictCont (f : ℝ → Ω → ι → ℝ) (hf : ∀ ω ∈ good, ∀ i,
      ContinuousOn (fun t => f t ω i) (Icc (a:ℝ) b)) (i : ι) :
      ∀ᵐ ω ∂P, ContinuousOn (fun t => restrictPath f i t ω) (Icc (a:ℝ) b) := by
    apply ae_of_all
    intro ω
    by_cases hω : ω ∈ good
    · simpa only [restrictPath,indicator_of_mem hω] using hf ω hω i
    · simpa only [restrictPath,indicator_of_notMem hω] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc (a:ℝ) b))
  have hRestrictBound (f : ℝ → Ω → ι → ℝ) (hf : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i,
      |f t ω i| ≤ M) (i : ι) : ∀ᵐ ω ∂P, ∀ t ∈ Icc (a:ℝ) b, |restrictPath f i t ω| ≤ M := by
    apply ae_of_all
    intro ω t ht
    by_cases hω : ω ∈ good
    · simpa only [restrictPath,indicator_of_mem hω] using hf ω hω t ht i
    · simp only [restrictPath,indicator_of_notMem hω,abs_zero,hM₀]
  have hJoint (f : ℝ → Ω → ι → ℝ) (i : ι) (hf : Measurable (fun q : ℝ × Ω => f q.1 q.2 i)) :
      Measurable (fun q : ℝ × Ω => restrictPath f i q.1 q.2) :=
    hf.indicator (measurable_snd hGood)
  have hFixed (f : ℝ → Ω → ℝ) (hf : Measurable (fun q : ℝ × Ω => f q.1 q.2)) (t : ℝ) :
      AEMeasurable (f t) P := (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hIntegral (f : ℝ → Ω → ℝ) (hf : Measurable (fun q : ℝ × Ω => f q.1 q.2)) (m j : ℕ) :
      AEMeasurable (fun ω => ∫ t in (nodes m j:ℝ)..(nodes m (j+1):ℝ), f t ω) P :=
    (measurable_shortRangeTimeIntegral_of_joint f hf (by exact_mod_cast hNodes m (Nat.le_succ j))).aemeasurable
  have hdM (i : ι) (m j : ℕ) : AEMeasurable (d i (nodes m j)) P :=
    hFixed _ (hJoint _ i (hAmplitudeMeas i)) _
  have hrM (i : ι) (m j : ℕ) : AEMeasurable (r i (nodes m j)) P :=
    hFixed _ (hJoint _ i (hParticleMeas i)) _
  have hdI (i : ι) (m j : ℕ) : AEMeasurable (V i m j) P := hIntegral _ (hJoint _ i (hAmplitudeMeas i)) m j
  have hrI (i : ι) (m j : ℕ) : AEMeasurable (A i m j) P := hIntegral _ (hJoint _ i (hParticleMeas i)) m j
  have hdB := hRestrictBound _ hAmplitude
  have hrB := hRestrictBound _ hParticle
  have hRInt (i : ι) (m j : ℕ) (hj : j < steps m) : Integrable (R i m j) P := by
    obtain ⟨hV,hD⟩ := integrable_shortRange_grid_time_drift (d i) nodes steps hNodes hLeft hRight (hdB i)
      (fun m j _ => hdM i m j) (fun m j _ => hdI i m j) m j hj
    obtain ⟨_,hR⟩ := integrable_shortRange_grid_time_drift (r i) nodes steps hNodes hLeft hRight (hrB i)
      (fun m j _ => hrM i m j) (fun m j _ => hrI i m j) m j hj
    exact integrable_shortRangeWeightedStepResidual (hB i) (hNodes m (Nat.le_succ j)) σ (Δ m j)
      (V i m j) (d i (nodes m j)) (A i m j) (r i (nodes m j)) hV hD hR (hrI i m j)
      (abs_shortRange_boundedTimeIntegral_grid nodes steps hNodes hLeft hRight (r i) (hrB i) m j hj)
  have hLim (i : ι) : Tendsto (fun m => ∫ ω, ∑ j ∈ Finset.range (steps m), R i m j ω ∂P) atTop (𝓝 0) :=
    tendsto_integral_sum_shortRangeIntegratedGridResidual (hB i) hab nodes steps hNodes hLeft hRight hMeshZero hMesh
      (d i) (r i) hM₀ (hRestrictCont _ hAmplitudeCont i) (hRestrictCont _ hParticleCont i) (hdB i) (hrB i)
      (fun m j _ => hdM i m j) (fun m j _ => hrM i m j) (fun m j _ => hdI i m j) (fun m j _ => hrI i m j)
  let total (m : ℕ) (ω : Ω) := K*(∑ j ∈ Finset.range (steps m), ∑ i, R i m j ω)
  have hTotalInt (m : ℕ) : Integrable (total m) P :=
    (integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun i _ => hRInt i m j (Finset.mem_range.mp hj)).const_mul K
  have hTotalNN (m : ℕ) : 0 ≤ᵐ[P] total m := ae_of_all _ fun ω => mul_nonneg hK
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => shortRangeWeightedStepResidual_nonneg
      (sub_nonneg.mpr (by exact_mod_cast hNodes m (Nat.le_succ j))) _ _ _ _ _)
  have hTotalLim : Tendsto (fun m => ∫ ω, total m ω ∂P) atTop (𝓝 0) := by
    have hSum : Tendsto (fun m => ∑ i, ∫ ω, ∑ j ∈ Finset.range (steps m), R i m j ω ∂P) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hLim i)
    have hEq (m : ℕ) : (∫ ω, total m ω ∂P) = K*(∑ i, ∫ ω, ∑ j ∈ Finset.range (steps m), R i m j ω ∂P) := by
      unfold total
      simp_rw [Finset.sum_comm (s := Finset.range (steps m))]
      rw [integral_const_mul,integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ fun j hj => hRInt i m j (Finset.mem_range.mp hj))]
    simp_rw [hEq]
    simpa only [mul_zero] using hSum.const_mul K
  have hProb := tendsto_measure_gt_of_integral_nonneg_tendsto_zero P total hTotalInt hTotalNN hTotalLim hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hProb (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hMeshZero.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with m hm
  apply measure_mono
  rintro ω ⟨hω,hErr⟩
  have hCell (j : ℕ) (hj : j < steps m) (i : ι) :
      p.cellError σ (nodes m j) (nodes m (j+1)) (noise i m j ω) ω i ≤ K*R i m j ω := by
    have hs : a ≤ nodes m j := hLeft m ▸ hNodes m (Nat.zero_le j)
    have ht : nodes m (j+1) ≤ b := hRight m ▸ hNodes m hj
    have h := p.cellError_le_weightedStepResidual hM hs (hNodes m (Nat.le_succ j)) ht
      ((hMesh m j hj).trans hm.le) (hEq ω hω) (hProfile ω hω) (hDiff ω hω) (hAmplitude ω hω)
      (hParticle ω hω) i
    simpa only [K,R,Δ,V,A,d,r,restrictPath,indicator_of_mem hω,noise] using h
  have hBound : (∑ j ∈ Finset.range (steps m), ∑ i,
      p.cellError σ (nodes m j) (nodes m (j+1)) (noise i m j ω) ω i) ≤ total m ω := by
    unfold total
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i _ => hCell j (Finset.mem_range.mp hj) i
  exact lt_of_lt_of_le hErr hBound

end LevyProbe
