module

public import Gaussian.ShortRangeComparisonMeshApprox
public import Gaussian.ShortRangeDyadicGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative maximal comparison-energy tail for continuous integrated dynamics. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: LSY v4 (3.115) for one lower time, from
integrated amplitude and particle equations, the joint normalized rank
increment law, and the deterministic good-event comparison envelopes. -/
theorem measure_good_shortRangeComparisonEnergyRemainder_max_gt_le_of_integrated
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ShortRangeComparisonPaths Ω ι) (ℱ : Filtration ℝ≥0 (‹MeasurableSpace Ω›))
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => B i t ω-B i s ω)
      (Measure.pi fun _ : ι => gaussianReal 0 (t-s)) P)
    (hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) P)
    {a b : ℝ≥0} {s₀ s₁ scale σ C M threshold : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁)
    (ha : s₁ ≤ (a:ℝ)) (hab : a ≤ b) (hScale : 0 < scale) (hVariance : σ^2 = 2*scale)
    (hC : 0 < C) (hM : 1 ≤ M) (hThreshold : 0 < threshold)
    (hDiffMeas : ∀ t, Measurable (p.diff t)) (hDiffAdapted : ∀ t : ℝ≥0, t ∈ Icc a b → Measurable[ℱ t] (p.diff t))
    (hGradAdapted : ∀ t : ℝ≥0, t ∈ Icc a b → Measurable[ℱ t] (p.grad t))
    (hHessAdapted : ∀ t : ℝ≥0, t ∈ Icc a b → Measurable[ℱ t] (p.hess t))
    (hDriftMeas : Measurable (fun q : ℝ × Ω => p.drift scale σ q.1 q.2))
    (hAmplitudeMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i))
    (hParticleMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.particleDrift q.1 q.2 i))
    (good : Set Ω) (hGood : MeasurableSet good)
    (hEq : ∀ ω ∈ good, p.IntegratedOn B σ a b ω)
    (hProfile : ∀ ω ∈ good, ShortRangeComparisonProfileTaylorOn p.profile a b M ω)
    (hDiffCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.diff t ω i) (Icc (a:ℝ) b))
    (hDriftCont : ∀ ω ∈ good, ContinuousOn (fun t => p.drift scale σ t ω) (Icc (a:ℝ) b))
    (hAmplitudeCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc (a:ℝ) b))
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.particleDrift t ω i) (Icc (a:ℝ) b))
    (hDiff : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i, |p.diff t ω i| ≤ C/(t+s₁))
    (hGrad : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i, |p.grad t ω i| ≤ C/((t+s₁)*(t-s₁+s₀)))
    (hMass : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, scale*(∑ i, |p.grad t ω i|) ≤ C/(t-s₁+s₀)) :
    P (good ∩ {ω | ∃ u ∈ Icc (a:ℝ) b, threshold < |shortRangeComparisonEnergyRemainder
        scale a p.diff (p.drift scale σ) ω u|}) ≤
      2*ENNReal.ofReal (Real.exp (-threshold^2/(16*((8*scale^2*C^4)*shortRangeBracketBudget s₀ s₁ a)))) := by
  let nodes := matrixBrownianShiftedDyadicTime a (b-a)
  let steps (m : ℕ) := (2:ℕ)^m
  let t (m j : ℕ) := (nodes m j:ℝ)
  let mesh (m : ℕ) := ((b-a:ℝ≥0):ℝ)/(2:ℝ)^m
  let variance (m j : ℕ) := nodes m (j+1)-nodes m j
  let noise (m j : ℕ) (ω : Ω) (i : ι) := B i (nodes m (j+1)) ω-B i (nodes m j) ω
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hNodes (m : ℕ) : Monotone (nodes m) := monotone_matrixBrownianShiftedDyadicTime _ _ _
  have hLeft (m : ℕ) : nodes m 0 = a := by simp [nodes,matrixBrownianShiftedDyadicTime]
  have hRight (m : ℕ) : nodes m (steps m) = b := by
    simp only [nodes,steps,matrixBrownianShiftedDyadicTime,matrixBrownianDyadicTime_last,add_tsub_cancel_of_le hab]
  have hIn (m j : ℕ) : nodes m j ∈ Icc a b := by
    refine ⟨hLeft m ▸ hNodes m (Nat.zero_le j),?_⟩
    have hTruncate : nodes m j = nodes m (min j (steps m)) := by
      simp only [nodes,steps,matrixBrownianShiftedDyadicTime,matrixBrownianDyadicTime,min_assoc,min_self]
    rw [hTruncate,← hRight m]
    exact hNodes m (min_le_right _ _)
  have hTL (m : ℕ) : t m 0 = a := congrArg NNReal.toReal (hLeft m)
  have hTR (m : ℕ) : t m (steps m) = b := congrArg NNReal.toReal (hRight m)
  have hTMono (m : ℕ) : Monotone (t m) := fun _ _ h => NNReal.coe_le_coe.mpr (hNodes m h)
  have hMesh (m j : ℕ) (hj : j < steps m) : t m (j+1)-t m j ≤ mesh m :=
    (matrixBrownianShiftedDyadicTime_mesh a (b-a) hj).le
  have hMeshZero : Tendsto mesh atTop (𝓝 0) := tendsto_matrixBrownianShiftedDyadicTime_mesh (b-a)
  have hMeshNN (m : ℕ) : 0 ≤ mesh m := by unfold mesh; positivity
  obtain ⟨index,hIndex,hIndexLim⟩ := exists_shortRangeGridObservationIndices t steps hTL hTR mesh hMeshNN hMesh hMeshZero
  let F (m : ℕ) : Filtration ℕ (‹MeasurableSpace Ω›) :=
    ⟨fun j => ℱ (nodes m j),fun _ _ h => ℱ.mono (hNodes m h),fun j => ℱ.le (nodes m j)⟩
  have hNoise (m j : ℕ) : Measurable[F m (j+1)] (noise m j) := by
    let _ : MeasurableSpace Ω := F m (j+1)
    apply measurable_pi_iff.mpr
    intro i
    exact ((hB i).adapted (nodes m (j+1))).sub
      (((hB i).adapted (nodes m j)).mono (ℱ.mono (hNodes m (Nat.le_succ j))) le_rfl)
  have hGridLaw (m j : ℕ) : HasLaw (noise m j) (Measure.pi fun _ : ι => gaussianReal 0 (variance m j)) P :=
    hLaw _ _ (hNodes m (Nat.le_succ j))
  have hGridFresh (m j : ℕ) : Indep (F m j) (MeasurableSpace.comap (noise m j) inferInstance) P :=
    hFresh _ _ (hNodes m (Nat.le_succ j))
  have hMeasureQuad (m j : ℕ) : Measurable[F m j] (p.quadraticCoeff scale σ (t m j)) := by
    let _ : MeasurableSpace Ω := F m j
    apply measurable_pi_iff.mpr
    intro i
    have hD := (measurable_pi_apply i).comp (hDiffAdapted (nodes m j) (hIn m j))
    have hG := (measurable_pi_apply i).comp (hGradAdapted (nodes m j) (hIn m j))
    have hH := (measurable_pi_apply i).comp (hHessAdapted (nodes m j) (hIn m j))
    exact (((hG.pow_const 2).mul_const (σ^2)).sub ((hD.mul hH).mul_const (σ^2))).const_mul scale
  let M' := max M (C/((a:ℝ)+s₁))
  have hMa : M ≤ M' := le_max_left _ _
  have hProfile' (ω : Ω) (hω : ω ∈ good) : ShortRangeComparisonProfileTaylorOn p.profile a b M' ω :=
    (hProfile ω hω).mono hMa
  have hDiff' (ω : Ω) (hω : ω ∈ good) (u : ℝ) (hu : u ∈ Icc (a:ℝ) b) (i : ι) : |p.diff u ω i| ≤ M' := by
    have hPos : 0 < (a:ℝ)+s₁ := by linarith only [ha,h₁]
    exact (hDiff ω hω u hu i).trans ((div_le_div_of_nonneg_left hC.le hPos (add_le_add hu.1 le_rfl)).trans
      (le_max_right _ _))
  have hApprox (u : Icc (a:ℝ) (b:ℝ)) := tendsto_measure_good_shortRangeComparisonEnergyRemainder_sub_grid_gt_zero
    p B (fun i => (hB i).toIsPreBrownianReal) hScale σ hab nodes steps hNodes hLeft hRight mesh hMeshZero hMeshNN
    hMesh F hNoise hGridLaw hGridFresh hDiffMeas hMeasureQuad hDriftMeas hAmplitudeMeas hParticleMeas good hGood
    (hM.trans hMa) (half_pos hThreshold) hEq hProfile' hDiff' hDiffCont hDriftCont hAmplitudeCont hParticleCont u
    (fun m => index m u) (fun m => hIndex m u) (hIndexLim u)
  exact measure_good_shortRangeComparisonEnergyRemainder_max_gt_le h₀ h₁ ha hab' hScale hVariance hC hThreshold
    t steps index hIndex hTMono hTL hTR mesh hMesh hMeshZero F variance noise
    (fun m j => NNReal.coe_sub (hNodes m (Nat.le_succ j))) hNoise hGridLaw hGridFresh good p.diff p.grad (p.drift scale σ)
    (fun m j => hDiffAdapted (nodes m j) (hIn m j)) (fun m j => hGradAdapted (nodes m j) (hIn m j)) hDiffCont
    (fun ω hω => (hDriftCont ω hω).intervalIntegrable_of_Icc hab') hDiff hGrad hMass hApprox

end LevyProbe
