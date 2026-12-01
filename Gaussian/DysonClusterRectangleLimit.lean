module

public import Gaussian.DysonClusterRectangleBound
public import Gaussian.ShortRangeIntegratedGridResidual

/-! The integrated coordinate drift errors vanish for the stopped radial test. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Interval NNReal Topology

namespace LevyProbe

/-- Multiplying the drift rectangle error by a safe-prefix indicator preserves
integrability, and its total expected absolute error still tends to zero. -/
theorem integrable_tendsto_dysonCluster_driftRectangles
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℝ≥0} (hab : a ≤ b)
    (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → ((t k (j+1):ℝ)-t k j) ≤ μ k)
    (x : ℕ → ℕ → Ω → ι → ℝ) (r : ℝ → Ω → ι → ℝ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M K J : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hF : ∀ u, |deriv f u| ≤ M)
    (G : ℕ → ℕ → Set Ω) (hG : ∀ k j, MeasurableSet (G k j))
    (hX : ∀ k j, AEMeasurable (x k j) P)
    (hSafe : ∀ k j, ∀ᵐ w ∂P, w ∈ G k j → ‖x k j w‖ ≤ K)
    (hrC : ∀ᵐ w ∂P, ∀ i : ι, ContinuousOn (fun s => r s w i) (Icc (a:ℝ) b))
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (a:ℝ) b → |r s w i| ≤ J)
    (hrM : ∀ k j, j < m k → AEMeasurable (r (t k j)) P)
    (hrI : ∀ k j, j < m k → ∀ i, AEMeasurable
      (fun w => ∫ s in (t k j : ℝ)..(t k (j+1) : ℝ), r s w i) P) :
    let h (k j : ℕ) := (t k (j+1):ℝ)-t k j
    let d (k j : ℕ) (w : Ω) (i : ι) := ∫ s in (t k j:ℝ)..(t k (j+1):ℝ), r s w i
    let e (k j : ℕ) := (G k j).indicator
      (fun w => dysonClusterDriftRectangle f (h k j) (x k j w) (d k j w) (r (t k j) w))
    (∀ k j, j < m k → Integrable (e k j) P) ∧
      Tendsto (fun k => ∑ j ∈ Finset.range (m k), ∫ w, |e k j w| ∂P) atTop (𝓝 0) := by
  classical
  intro h d e
  let A := M*(4*(Fintype.card ι:ℝ)*K)
  let R (i : ι) (k j : ℕ) (w : Ω) := |d k j w i-r (t k j) w i*h k j|
  have hA : 0 ≤ A := by unfold A; positivity
  have hM' (k j : ℕ) (hj : j < m k) (i : ι) : AEMeasurable (fun w => r (t k j) w i) P :=
    (measurable_pi_apply i).comp_aemeasurable (hrM k j hj)
  have hRInt (i : ι) (k j : ℕ) (hj : j < m k) : Integrable (R i k j) P := by
    have hb := hrB.mono fun w hw s hs => hw i s hs
    obtain ⟨h₁,h₂⟩ := integrable_shortRange_grid_time_drift (fun s w => r s w i)
      t m ht hLeft hRight hb (fun k j hj => hM' k j hj i) (fun k j hj => hrI k j hj i) k j hj
    exact (h₁.sub (h₂.mul_const (h k j))).abs
  have hLim (i : ι) : Tendsto (fun k => ∫ w, ∑ j ∈ Finset.range (m k), R i k j w ∂P) atTop (𝓝 0) := by
    have hT (k : ℕ) : Monotone (fun j => (t k j:ℝ)) := fun _ _ hij => by exact_mod_cast ht k hij
    apply tendsto_integral_sum_shortRange_finiteVariationError (by exact_mod_cast hab)
      (fun s w => r s w i) (hrC.mono fun _ hw => hw i)
      (hrB.mono fun _ hw s hs => hw i s hs) (fun k j => (t k j:ℝ)) m hT
      (fun k => congrArg NNReal.toReal (hLeft k)) (fun k => congrArg NNReal.toReal (hRight k))
    · intro δ hδ
      filter_upwards [hμ.eventually_lt_const hδ] with k hk j hj
      exact (hMesh k j hj).trans_lt hk
    · intro k j hj
      have hMeas := (hM' k j hj i).mul_const (h k j)
      exact ((hrI k j hj i).sub hMeas).abs.aestronglyMeasurable
  have hDom (k j : ℕ) : ∀ᵐ w ∂P, |e k j w| ≤ A*(∑ i, R i k j w) := by
    filter_upwards [hSafe k j] with w hw
    by_cases hs : w ∈ G k j
    · rw [show e k j w = _ from indicator_of_mem hs _]
      have hSum : (∑ i, |d k j w i-h k j*r (t k j) w i|) = ∑ i, R i k j w :=
        Finset.sum_congr rfl fun i _ => by
          change |d k j w i-h k j*r (t k j) w i| = |d k j w i-r (t k j) w i*h k j|
          rw [mul_comm (h k j)]
      have h := abs_dysonClusterDriftRectangle_le hM hK hF (h k j) (x k j w)
        (d k j w) (r (t k j) w) (hw hs)
      rw [hSum] at h
      exact h
    · rw [show e k j w = 0 from indicator_of_notMem hs _,abs_zero]
      exact mul_nonneg hA (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hMeas (k j : ℕ) (hj : j < m k) : AEMeasurable (e k j) P := by
    have hx := hX k j
    have hd : AEMeasurable (d k j) P := AEMeasurable.of_eval fun i => hrI k j hj i
    have hd' := hd.sub ((hrM k j hj).const_smul (h k j))
    have hp := continuous_dysonClusterCenteredDot.measurable.comp_aemeasurable (hx.prodMk hd')
    have hRad := continuous_dysonClusterRadiusSq.measurable.comp_aemeasurable hx
    have hf' : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    have ht : AEMeasurable
        (fun w => dysonClusterDriftRectangle f (h k j) (x k j w) (d k j w) (r (t k j) w)) P :=
      (hf'.measurable.comp_aemeasurable hRad).mul (aemeasurable_const.mul hp)
    exact ht.indicator (hG k j)
  have hUpInt (k j : ℕ) (hj : j < m k) : Integrable (fun w => A*(∑ i, R i k j w)) P :=
    (integrable_finsetSum _ fun i _ => hRInt i k j hj).const_mul A
  have hI (k j : ℕ) (hj : j < m k) : Integrable (e k j) P :=
    (hUpInt k j hj).mono' (hMeas k j hj).aestronglyMeasurable
      ((hDom k j).mono fun _ hw => by simpa only [Real.norm_eq_abs] using hw)
  refine ⟨hI,?_⟩
  have hlo (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range (m k), ∫ w, |e k j w| ∂P :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hup (k : ℕ) : (∑ j ∈ Finset.range (m k), ∫ w, |e k j w| ∂P) ≤
      A*(∑ i, ∫ w, ∑ j ∈ Finset.range (m k), R i k j w ∂P) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (m k), ∫ w, A*(∑ i, R i k j w) ∂P := Finset.sum_le_sum fun j hj =>
        integral_mono_ae (hI k j (Finset.mem_range.mp hj)).abs (hUpInt k j (Finset.mem_range.mp hj)) (hDom k j)
      _ = A*(∑ j ∈ Finset.range (m k), ∑ i, ∫ w, R i k j w ∂P) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [integral_const_mul,integral_finsetSum _ (fun i _ => hRInt i k j (Finset.mem_range.mp hj))]
      _ = _ := by
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j hj => hRInt i k j (Finset.mem_range.mp hj))).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlo hup
  simpa only [Finset.sum_const_zero,mul_zero] using (tendsto_finsetSum Finset.univ (fun i _ => hLim i)).const_mul A

end LevyProbe
