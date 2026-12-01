module

public import Gaussian.ShortRangeComparisonMeshPrefix
public import Gaussian.ShortRangeComparisonTaylorLocalization
public import Gaussian.ShortRangeGridObservation
public import Gaussian.ShortRangeMeshErrorUnion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Convergence in probability of the linear mesh approximation to comparison energy. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace LevyProbe

variable {Ω ι : Type*} [Fintype ι]

/-- On continuous comparison paths the normalized remainder is continuous in its endpoint. -/
theorem continuousOn_shortRangeComparisonEnergyRemainder
    (diff : ℝ → Ω → ι → ℝ) (drift : ℝ → Ω → ℝ) {a b : ℝ} (hab : a ≤ b) (scale : ℝ) (ω : Ω)
    (hDiff : ∀ i, ContinuousOn (fun t => diff t ω i) (Icc a b))
    (hDrift : ContinuousOn (fun t => drift t ω) (Icc a b)) :
    ContinuousOn (shortRangeComparisonEnergyRemainder scale a diff drift ω) (Icc a b) := by
  have hE : ContinuousOn (fun t => scale*∑ i, (diff t ω i)^2) (Icc a b) :=
    (continuousOn_finsetSum _ fun i _ => (hDiff i).pow 2).const_mul _
  have hE₀ : ContinuousOn (fun _ : ℝ => scale*∑ i, (diff a ω i)^2) (Icc a b) := continuousOn_const
  have hDInt : IntervalIntegrable (fun t => drift t ω) volume a b := hDrift.intervalIntegrable_of_Icc hab
  have hK := intervalIntegral.continuousOn_primitive_interval' hDInt
    (left_mem_uIcc : a ∈ uIcc a b)
  rw [uIcc_of_le hab] at hK
  exact (hE.sub hE₀).sub hK

/-- `universalityperturbation2`: the deterministic mesh linear noise
converges to the exact real energy-minus-drift remainder, at each fixed
observation time on the good event. Quadratic covariance, the six Taylor
residuals, and rectangle errors tend to zero separately. -/
theorem tendsto_measure_good_shortRangeComparisonEnergyRemainder_sub_grid_gt_zero
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (p : ShortRangeComparisonPaths Ω ι)
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsPreBrownianReal (B i) P) {scale : ℝ} (hScale : 0 < scale) (σ : ℝ)
    {a b : ℝ≥0} (hab : a ≤ b) (nodes : ℕ → ℕ → ℝ≥0) (steps : ℕ → ℕ)
    (hNodes : ∀ m, Monotone (nodes m)) (hLeft : ∀ m, nodes m 0 = a) (hRight : ∀ m, nodes m (steps m) = b)
    (mesh : ℕ → ℝ) (hMeshZero : Tendsto mesh atTop (𝓝 0)) (hMeshNN : ∀ m, 0 ≤ mesh m)
    (hMesh : ∀ m j, j < steps m → (nodes m (j+1):ℝ)-nodes m j ≤ mesh m)
    (ℱ : ℕ → Filtration ℕ (‹MeasurableSpace Ω›))
    (hNoise : ∀ m j, Measurable[ℱ m (j+1)] (fun ω i => B i (nodes m (j+1)) ω-B i (nodes m j) ω))
    (hLaw : ∀ m j, HasLaw (fun ω i => B i (nodes m (j+1)) ω-B i (nodes m j) ω)
      (Measure.pi fun _ : ι => gaussianReal 0 (nodes m (j+1)-nodes m j)) P)
    (hFresh : ∀ m j, Indep (ℱ m j) (MeasurableSpace.comap
      (fun ω i => B i (nodes m (j+1)) ω-B i (nodes m j) ω) inferInstance) P)
    (hDiffMeas : ∀ t, Measurable (p.diff t)) (hQuadMeas : ∀ m j,
      Measurable[ℱ m j] (p.quadraticCoeff scale σ (nodes m j)))
    (hDriftMeas : Measurable (fun q : ℝ × Ω => p.drift scale σ q.1 q.2))
    (hAmplitudeMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i))
    (hParticleMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.particleDrift q.1 q.2 i))
    (good : Set Ω) (hGood : MeasurableSet good) {M threshold : ℝ} (hM : 1 ≤ M) (hThreshold : 0 < threshold)
    (hEq : ∀ ω ∈ good, p.IntegratedOn B σ a b ω)
    (hProfile : ∀ ω ∈ good, ShortRangeComparisonProfileTaylorOn p.profile a b M ω)
    (hDiff : ∀ ω ∈ good, ∀ t ∈ Icc (a:ℝ) b, ∀ i, |p.diff t ω i| ≤ M)
    (hDiffCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.diff t ω i) (Icc (a:ℝ) b))
    (hDriftCont : ∀ ω ∈ good, ContinuousOn (fun t => p.drift scale σ t ω) (Icc (a:ℝ) b))
    (hAmplitudeCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc (a:ℝ) b))
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.particleDrift t ω i) (Icc (a:ℝ) b))
    (u : Icc (a:ℝ) (b:ℝ)) (index : ℕ → ℕ) (hIndex : ∀ m, index m ≤ steps m)
    (hIndexLim : Tendsto (fun m => (nodes m (index m):ℝ)) atTop (𝓝 u.val)) :
    Tendsto (fun m => P (good ∩ {ω | threshold < |shortRangeComparisonEnergyRemainder scale a p.diff
      (p.drift scale σ) ω u.val - shortRangeGaussianGridSum
        (fun j => shortRangeComparisonEnergyNoiseCoeff scale σ p.diff p.grad (nodes m j))
        (fun j ω i => B i (nodes m (j+1)) ω-B i (nodes m j) ω) (index m) ω|})) atTop (𝓝 0) := by
  let R (t : ℝ) (ω : Ω) := shortRangeComparisonEnergyRemainder scale a p.diff (p.drift scale σ) ω t
  let t (m j : ℕ) : ℝ := nodes m j
  let v (m j : ℕ) := nodes m (j+1)-nodes m j
  let noise (m j : ℕ) (ω : Ω) (i : ι) := B i (nodes m (j+1)) ω-B i (nodes m j) ω
  let linear (m : ℕ) := shortRangeGaussianGridSum
    (fun j => shortRangeComparisonEnergyNoiseCoeff scale σ p.diff p.grad (t m j)) (noise m) (index m)
  let qCoeff (m j : ℕ) := p.quadraticCoeff scale σ (t m j)
  let quadratic (m : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (index m),
    weightedCenteredSquare (fun _ => v m j) (qCoeff m j ω) (noise m j ω)
  let taylor (m : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (steps m), ∑ i,
    p.cellError σ (t m j) (t m (j+1)) (noise m j ω i) ω i
  let rect (m : ℕ) (ω : Ω) := shortRangeRectangleError (fun s => p.drift scale σ s ω) (t m) (steps m)
  let sample (m : ℕ) (ω : Ω) := R u.val ω - R (t m (index m)) ω
  let cut := threshold/4
  have hCut : 0 < cut := by dsimp only [cut]; positivity
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hMono (m : ℕ) : Monotone (t m) := fun _ _ h => by exact_mod_cast hNodes m h
  have hL (m : ℕ) : t m 0 = a := congrArg NNReal.toReal (hLeft m)
  have hR (m : ℕ) : t m (steps m) = b := congrArg NNReal.toReal (hRight m)
  have hNode (m j : ℕ) (hj : j ≤ steps m) : t m j ∈ Icc (a:ℝ) (b:ℝ) :=
    ⟨hL m ▸ hMono m (Nat.zero_le j),hR m ▸ hMono m hj⟩
  have hCell (m j : ℕ) (hj : j < steps m) : Icc (t m j) (t m (j+1)) ⊆ Icc (a:ℝ) (b:ℝ) :=
    Icc_subset_Icc (hNode m j hj.le).1 (hNode m (j+1) hj).2
  have hVar (m j : ℕ) : (v m j:ℝ) = t m (j+1)-t m j := NNReal.coe_sub (hNodes m (Nat.le_succ j))
  have hProfBound (ω : Ω) (hω : ω ∈ good) (s : ℝ) (hs : s ∈ Icc (a:ℝ) b) (i : ι) :
      |p.quadraticCoeff scale σ s ω i| ≤ 2*scale*M^2*σ^2 := by
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    have hG : |p.grad s ω i| ≤ M := (hProfile ω hω).gradBound s hs (p.position s ω i)
    have hH : |p.hess s ω i| ≤ M := (hProfile ω hω).hessBound s hs (p.position s ω i)
    have hGSq : (p.grad s ω i)^2 ≤ M^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (p.grad s ω i)) hM₀).2 hG
    have hDH : |p.diff s ω i| * |p.hess s ω i| ≤ M^2 := by
      rw [pow_two]
      exact mul_le_mul (hDiff ω hω s hs i) hH (abs_nonneg _) hM₀
    unfold ShortRangeComparisonPaths.quadraticCoeff shortRangeComparisonEnergyQuadraticCoeff
    rw [abs_mul,abs_of_nonneg hScale.le]
    have hInside : |(p.grad s ω i)^2*σ^2-p.diff s ω i*p.hess s ω i*σ^2| ≤
        M^2*σ^2+M^2*σ^2 := by
      calc
        _ ≤ |(p.grad s ω i)^2*σ^2| + |p.diff s ω i*p.hess s ω i*σ^2| := abs_sub _ _
        _ = (p.grad s ω i)^2*σ^2+(|p.diff s ω i| * |p.hess s ω i|)*σ^2 := by
          simp only [abs_mul,abs_of_nonneg (sq_nonneg (p.grad s ω i)),abs_of_nonneg (sq_nonneg σ)]
        _ ≤ M^2*σ^2+M^2*σ^2 := add_le_add (mul_le_mul_of_nonneg_right hGSq (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hDH (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hInside hScale.le).trans_eq (by ring)
  have hQuadratic : Tendsto (fun m => P (good ∩ {ω | cut < |quadratic m ω|})) atTop (𝓝 0) := by
    apply tendsto_measure_good_shortRangeQuadraticGrid_gt_zero ℱ v qCoeff noise index t mesh
      (C := 2*scale*M^2*σ^2) (T := (b:ℝ)-a) (by positivity) hCut hMeshZero hMeshNN hVar
      (fun m j hj => (hVar m j) ▸ hMesh m j (hj.trans_le (hIndex m)))
      (fun m => by rw [hL m]; exact sub_le_sub_right (hNode m (index m) (hIndex m)).2 _)
      hQuadMeas hNoise hLaw hFresh good
    intro ω hω m j hj i
    exact hProfBound ω hω (t m j) (hNode m j (hj.le.trans (hIndex m))) i
  have hTaylorAux := tendsto_measure_good_shortRangeComparisonTaylorError_gt_zero p B hB σ hab nodes steps
    hNodes hLeft hRight mesh hMeshZero hMesh good hGood hM (div_pos hCut hScale) hEq hProfile hDiff
    hAmplitudeCont hParticleCont hAmplitudeMeas hParticleMeas
  have hTaylor : Tendsto (fun m => P (good ∩ {ω | cut < scale*taylor m ω})) atTop (𝓝 0) := by
    simpa only [taylor,t,noise,div_lt_iff₀ hScale,mul_comm scale] using hTaylorAux
  have hGridDrift (m j : ℕ) (hj : j < steps m) (ω : Ω) (hω : ω ∈ good) :
      IntervalIntegrable (fun s => p.drift scale σ s ω) volume (t m j) (t m (j+1)) :=
    ((hDriftCont ω hω).mono (hCell m j hj)).intervalIntegrable_of_Icc (hMono m (Nat.le_succ j))
  have hRectPath (ω : Ω) (hω : ω ∈ good) : Tendsto (fun m => rect m ω) atTop (𝓝 0) :=
    tendsto_shortRangeRectangleError_zero hab' _ (hDriftCont ω hω) t steps hMono hL hR
      (fun δ hδ => (hMeshZero.eventually_lt_const hδ).mono fun m hm j hj => (hMesh m j hj).trans_lt hm)
  have hDriftAt (s : ℝ) : Measurable (p.drift scale σ s) :=
    hDriftMeas.comp (measurable_const.prodMk measurable_id)
  have hRectMeas (m : ℕ) : Measurable (rect m) := by
    unfold rect shortRangeRectangleError
    refine Finset.measurable_sum _ fun j _ => ((measurable_shortRangeTimeIntegral_of_joint _ hDriftMeas
      (hMono m (Nat.le_succ j))).sub ((hDriftAt (t m j)).mul_const _)).abs
  have hRect := tendsto_measure_good_abs_gt_of_pathwise_zero (P := P) good hGood rect
    (fun m => (hRectMeas m).aemeasurable) hRectPath hCut
  have hRectEq (m : ℕ) : {ω | cut < |rect m ω|} = {ω | cut < rect m ω} := by
    ext ω
    have hNonneg : 0 ≤ rect m ω := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [mem_ofPred_eq,abs_of_nonneg hNonneg]
  have hRectProb : Tendsto (fun m => P (good ∩ {ω | cut < rect m ω})) atTop (𝓝 0) := by
    simpa only [hRectEq] using hRect
  have hRMeas (s : ℝ) (hs : a ≤ s) : Measurable (R s) := by
    have hEnergy (t : ℝ) : Measurable (fun ω => scale*∑ i, (p.diff t ω i)^2) := by
      exact (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (hDiffMeas t)).pow_const 2).const_mul _
    exact ((hEnergy s).sub (hEnergy a)).sub (measurable_shortRangeTimeIntegral_of_joint _ hDriftMeas hs)
  have hSampleMeas (m : ℕ) : AEMeasurable (sample m) P :=
    ((hRMeas u.val u.property.1).sub (hRMeas (t m (index m)) (hNode m (index m) (hIndex m)).1)).aemeasurable
  have hSamplePath (ω : Ω) (hω : ω ∈ good) : Tendsto (fun m => sample m ω) atTop (𝓝 0) := by
    have hC := continuousOn_shortRangeComparisonEnergyRemainder p.diff (p.drift scale σ) hab' scale ω
      (hDiffCont ω hω) (hDriftCont ω hω)
    have hWithin : Tendsto (fun m => t m (index m)) atTop (𝓝[Icc (a:ℝ) (b:ℝ)] u.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨hIndexLim,Eventually.of_forall fun m => hNode m (index m) (hIndex m)⟩
    have hPath := (hC u.val u.property).tendsto.comp hWithin
    change Tendsto (fun m => R (t m (index m)) ω) atTop (𝓝 (R u.val ω)) at hPath
    simpa only [sample,sub_self] using (tendsto_const_nhds (x := R u.val ω)).sub hPath
  have hSample := tendsto_measure_good_abs_gt_of_pathwise_zero (P := P) good hGood sample hSampleMeas hSamplePath hCut
  let errors (i : Fin 4) (m : ℕ) (ω : Ω) : ℝ :=
    ![|quadratic m ω|,scale*taylor m ω,rect m ω,|sample m ω|] i
  refine tendsto_measure_good_abs_gt_of_finite_errors P good (fun m ω => R u.val ω-linear m ω)
    errors (cut := cut) ?_ ?_ ?_
  · norm_num [cut]; linarith only
  · apply Eventually.of_forall
    intro m ω hω
    have hp := p.abs_remainder_sub_meshNoise_le hScale.le σ (t m) (noise m) (v m) (hVar m)
      (hIndex m) ω (fun j hj => hGridDrift m j hj ω hω)
    have hp' : |R (t m (index m)) ω-linear m ω| ≤ |quadratic m ω| + scale*taylor m ω+rect m ω := by
      simpa only [R,linear,quadratic,qCoeff,taylor,rect,hL m] using hp
    have hTri := abs_sub_le (R u.val ω) (R (t m (index m)) ω) (linear m ω)
    simp only [errors,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    unfold sample at *
    linarith only [hTri,hp']
  · intro i
    fin_cases i
    · exact hQuadratic
    · exact hTaylor
    · exact hRectProb
    · exact hSample

end LevyProbe
