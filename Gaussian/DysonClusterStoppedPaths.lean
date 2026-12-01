module

public import Gaussian.DysonClusterPredictableStep
public import Gaussian.DysonClusterRectangleLimit
public import Gaussian.DysonClusterStoppedExpectation
public import Gaussian.DysonClusterTaylorLimit

/-! Lower expected collision barriers for continuous stopped finite Gaussian-increment paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Interval NNReal Topology

namespace LevyProbe

/-- The stopped radial test has an expected lower bound when its generator is
nonnegative on the safe path. The input noise consists of the whole fresh vector
on each deterministic cell, independent of the safe left prefix. -/
theorem integral_dysonCluster_boundedPaths_stopped_ge
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ≥0} (hab : a ≤ b)
    (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    (hNested : ∀ k l, k ≤ l → ∀ j ≤ m k, ∃ i ≤ m l, t l i = t k j)
    (hDense : ∀ u ∈ Icc (a:ℝ) b, ∀ δ > 0, ∃ k j, j ≤ m k ∧ dist (t k j:ℝ) u < δ)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → ((t k (j+1):ℝ)-t k j) ≤ μ k)
    (G : ℝ → Set Ω) (hG : ∀ s, MeasurableSet (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x r : ℝ → Ω → ι → ℝ) (B : ℕ → ℕ → Ω → ι → ℝ)
    (hx : ∀ s, Measurable (x s))
    (hxC : ∀ᵐ w ∂P, ContinuousOn (fun s => x s w) (Icc (a:ℝ) b))
    (hrC : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun s => r s w i) (Icc (a:ℝ) b))
    (hrM : ∀ k j, j < m k → AEMeasurable (r (t k j)) P)
    (hrI : ∀ k j, j < m k → ∀ i, AEMeasurable
      (fun w => ∫ s in (t k j:ℝ)..(t k (j+1):ℝ), r s w i) P)
    {v : ℝ≥0} (hv : 0 < v) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {M K J : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (h₀ : ∀ u, |f u| ≤ M) (h₁ : ∀ u, |deriv f u| ≤ M)
    (h₂ : ∀ u, |deriv (deriv f) u| ≤ M) (h₃ : ∀ u, |iteratedDeriv 3 f u| ≤ M)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (a:ℝ) b → |r s w i| ≤ J)
    (hSafe : ∀ s ∈ Icc (a:ℝ) b, ∀ᵐ w ∂P, w ∈ G s →
      ‖x s w‖ ≤ K ∧ 0 ≤ dysonClusterTestGenerator f (v:ℝ) (x s w) (r s w)) :
    let δ (k j : ℕ) := (t k (j+1):ℝ)-t k j
    let hδ (k j : ℕ) : 0 ≤ δ k j := sub_nonneg.mpr (by exact_mod_cast ht k (Nat.le_succ j))
    let A (k j : ℕ) : Set Ω := {w | ∀ l ≤ j, w ∈ G (t k l)}
    let D (k j : ℕ) (w : Ω) (i : ι) := ∫ s in (t k j:ℝ)..(t k (j+1):ℝ), r s w i
    (∀ k j, j < m k → HasLaw (B k j)
      (Measure.pi (fun _ : ι => gaussianReal 0 ⟨(v:ℝ)*δ k j,mul_nonneg v.coe_nonneg (hδ k j)⟩)) P) →
    (∀ k j, j < m k → IndepFun
      (fun w => ((A k j).indicator (fun _ : Ω => (1:ℝ)) w,(A k j).indicator (x (t k j)) w))
      (B k j) P) →
    (∀ k j, j < m k → ∀ᵐ w ∂P, x (t k (j+1)) w = x (t k j) w+B k j w+D k j w) →
    let τ (w : Ω) := sInf ((Icc (a:ℝ) b ∩ {s | w ∉ G s}) ∪ {(b:ℝ)})
    let F (s : ℝ) (w : Ω) := f (dysonClusterRadiusSq (x s w))
    Integrable (fun w => F (τ w) w) P ∧ (∫ w, F a w ∂P) ≤ ∫ w, F (τ w) w ∂P := by
  intro δ hδ A D hB hInd hPath τ F
  have hT (k : ℕ) : Monotone (fun j => (t k j:ℝ)) := fun _ _ h => by exact_mod_cast ht k h
  have hDate (k j : ℕ) (hj : j ≤ m k) : (t k j:ℝ) ∈ Icc (a:ℝ) b := by
    constructor
    · simpa only [hLeft k] using hT k (Nat.zero_le j)
    · simpa only [hRight k] using hT k hj
  have hA (k j : ℕ) : MeasurableSet (A k j) := measurableSet_dysonCluster_grid_active
    (fun l => G (t k l)) (fun l _ => hG _)
  have hSafe' (k j : ℕ) (hj : j ≤ m k) : ∀ᵐ w ∂P, w ∈ A k j →
      ‖x (t k j) w‖ ≤ K ∧ 0 ≤ dysonClusterTestGenerator f (v:ℝ) (x (t k j) w) (r (t k j) w) :=
    (hSafe _ (hDate k j hj)).mono fun _ hw ha => hw (ha j le_rfl)
  let X (k j : ℕ) : Ω → ι → ℝ := x (t k j)
  let As (k j : ℕ) : Set Ω := if j ≤ m k then A k j else ∅
  have hAs (k j : ℕ) : MeasurableSet (As k j) := by unfold As; split <;> simp_all
  have hXA (k j : ℕ) : ∀ᵐ w ∂P, w ∈ As k j → ‖X k j w‖ ≤ K := by
    by_cases h : j ≤ m k
    · simpa only [As,ite_eq_left h,X] using (hSafe' k j h).mono fun _ hw ha => (hw ha).1
    · exact ae_of_all _ fun w hw => by simp [As,h] at hw
  have hD (k j : ℕ) (hj : j < m k) : AEMeasurable (D k j) P :=
    AEMeasurable.of_eval fun i => hrI k j hj i
  have hDB (k j : ℕ) (hj : j < m k) : ∀ᵐ w ∂P, ‖D k j w‖ ≤ J*δ k j := by
    have hCoord (i : ι) : ∀ᵐ w ∂P, |D k j w i| ≤ J*δ k j :=
      abs_shortRange_boundedTimeIntegral_grid t m ht hLeft hRight (fun s w => r s w i)
        (hrB.mono fun _ hw => hw i) k j hj
    filter_upwards [ae_all_iff.mpr hCoord] with w hw
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hJ (hδ k j))).mpr
    exact fun i => by simpa only [Real.norm_eq_abs] using hw i
  let T (k j : ℕ) := (As k j).indicator (fun w => dysonClusterTaylorRemainder f (X k j w) (B k j w) (D k j w))
  let R (k j : ℕ) := (As k j).indicator (fun w => dysonClusterDriftRectangle f (δ k j) (X k j w) (D k j w) (r (t k j) w))
  obtain ⟨hTI,hTL⟩ := eventually_integrable_tendsto_dysonCluster_taylorRemainders (fun k j => (t k j:ℝ)) m hT
    (fun k => congrArg NNReal.toReal (hLeft k)) (fun k => congrArg NNReal.toReal (hRight k)) hμ hMesh
    X B D As hAs (fun k j => (hx _).aemeasurable) hD hv hJ hM hK hf h₁ h₂ h₃ hB hDB hXA
  obtain ⟨hRI,hRL⟩ := integrable_tendsto_dysonCluster_driftRectangles hab t m ht hLeft hRight hμ hMesh
    X r hf hM hK h₁ As hAs (fun k j => (hx _).aemeasurable) hXA hrC hrB hrM hrI
  let e (k : ℕ) := ∑ j ∈ Finset.range (m k), ((∫ w, |T k j w| ∂P)+(∫ w, |R k j w| ∂P))
  have he : Tendsto e atTop (𝓝 0) := by simpa only [e,Finset.sum_add_distrib,add_zero] using hTL.add hRL
  have hFM (s : ℝ) : Measurable (F s) := hf.continuous.measurable.comp
    (continuous_dysonClusterRadiusSq.measurable.comp (hx s))
  have hFC : ∀ᵐ w ∂P, ContinuousOn (fun s => F s w) (Icc (a:ℝ) b) := hxC.mono fun _ hw =>
    hf.continuous.comp_continuousOn (continuous_dysonClusterRadiusSq.comp_continuousOn hw)
  have hNested' (k l : ℕ) (hkl : k ≤ l) (j : ℕ) (hj : j ≤ m k) :
      ∃ i ≤ m l, (t l i : ℝ) = t k j := by
    obtain ⟨i,hi,hTime⟩ := hNested k l hkl j hj
    exact ⟨i,hi,congrArg NNReal.toReal hTime⟩
  apply integrable_integral_dysonCluster_stopped_ge_of_grids (by exact_mod_cast hab)
    (fun k j => (t k j:ℝ)) m hT (fun k => congrArg NNReal.toReal (hLeft k))
    (fun k => congrArg NNReal.toReal (hRight k)) hNested'
    hDense G hG hOpen F hFM hFC (fun s w => h₀ _) he
  filter_upwards [hTI] with k hk
  have hw := integral_dysonCluster_gridStop_ge (m k) (fun j => G (t k j)) (fun j => hG _)
    (fun j => F (t k j)) (fun j => hFM _) (fun j w => h₀ _) (fun j =>
      (∫ w, |T k j w| ∂P)+(∫ w, |R k j w| ∂P)) (fun j hj => by
      have he₁ : Integrable ((A k j).indicator (fun w => dysonClusterTaylorRemainder f
          (X k j w) (B k j w) (D k j w))) P := by simpa only [As,ite_eq_left hj.le] using hk j hj
      have he₂ : Integrable ((A k j).indicator (fun w => dysonClusterDriftRectangle f
          (δ k j) (X k j w) (D k j w) (r (t k j) w))) P := by
        simpa only [As,ite_eq_left hj.le] using hRI k j hj
      have h := integral_dysonCluster_indicator_sub_ge_of_step (A k j) (hA k j)
        (X k j) (X k (j+1)) (B k j) (D k j) (r (t k j))
        ((hx _).aemeasurable) ((hx _).aemeasurable) (hδ k j) (hB k j hj) (hInd k j hj)
        hf hM hK h₀ h₁ h₂ (hSafe' k j hj.le) (hPath k j hj) he₁ he₂
      simpa only [T,R,As,ite_eq_left hj.le,F,X,neg_add_rev,sub_eq_add_neg,add_comm] using h)
  simpa only [hLeft k,e] using hw

end LevyProbe
