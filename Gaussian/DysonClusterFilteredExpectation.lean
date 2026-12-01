module

public import Gaussian.DysonClusterFiltrationGrid
public import Gaussian.DysonClusterStoppedPaths
public import Gaussian.ShortRangeCappedDrift

/-! The radial stopped test on uniformly partitioned deterministic Brownian windows. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval NNReal ContDiff Topology

namespace LevyProbe

/-- A bounded stopped radial test has increasing expectation on an adapted window
with jointly Gaussian fresh increments. The mesh and drift-integral measurability follow
from the dyadic and quadrature results. -/
theorem integral_dysonCluster_filteredPaths_stopped_ge
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} (hab : a ≤ b)
    (G : ℝ → Set Ω) (hGM : ∀ s, MeasurableSet (G s)) (hGA : ∀ s : ℝ≥0, a ≤ s → MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x r : ℝ → Ω → ι → ℝ) (Δ : ℝ≥0 → ℝ≥0 → Ω → ι → ℝ)
    (hx : ∀ s, Measurable (x s)) (hxA : ∀ s : ℝ≥0, Measurable[ℱ s] (x s))
    (hxC : ∀ᵐ w ∂P, ContinuousOn (fun s => x s w) (Icc (a:ℝ) b))
    (hrC : ∀ w i, Continuous (fun s => r s w i)) (hrA : ∀ s : ℝ≥0, Measurable[ℱ s] (r s))
    {v : ℝ≥0} (hv : 0 < v)
    (hInc : ∀ (u w : ℝ≥0) (h : u ≤ w), a ≤ u → w ≤ b →
      HasLaw (Δ u w) (Measure.pi fun _ : ι => gaussianReal 0
        ⟨(v:ℝ)*((w:ℝ)-(u:ℝ)),mul_nonneg v.coe_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))⟩) P ∧
      Indep (MeasurableSpace.comap (Δ u w) inferInstance) (ℱ u) P)
    (hPath : ∀ (u w : ℝ≥0), u ≤ w → a ≤ u → w ≤ b → ∀ᵐ p ∂P,
      x w p = x u p + Δ u w p + fun i => ∫ s in (u:ℝ)..w, r s p i)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M K J : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (h₀ : ∀ u, |f u| ≤ M) (h₁ : ∀ u, |deriv f u| ≤ M)
    (h₂ : ∀ u, |deriv (deriv f) u| ≤ M) (h₃ : ∀ u, |iteratedDeriv 3 f u| ≤ M)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (a:ℝ) b → |r s w i| ≤ J)
    (hSafe : ∀ s ∈ Icc (a:ℝ) b, ∀ᵐ w ∂P, w ∈ G s →
      ‖x s w‖ ≤ K ∧ 0 ≤ dysonClusterTestGenerator f (v:ℝ) (x s w) (r s w)) :
    let τ (w : Ω) := sInf ((Icc (a:ℝ) b ∩ {s | w ∉ G s}) ∪ {(b:ℝ)})
    let F (s : ℝ) (w : Ω) := f (dysonClusterRadiusSq (x s w))
    Integrable (fun w => F (τ w) w) P ∧ (∫ w, F a w ∂P) ≤ ∫ w, F (τ w) w ∂P := by
  let t := matrixBrownianShiftedDyadicTime a (b-a)
  let m (k : ℕ) := 2^k
  have ht (k : ℕ) : Monotone (t k) := monotone_matrixBrownianShiftedDyadicTime a _ k
  have hLeft (k : ℕ) : t k 0 = a := by simp [t,matrixBrownianShiftedDyadicTime]
  have hRight (k : ℕ) : t k (m k) = b := by
    simp only [t,m,matrixBrownianShiftedDyadicTime,matrixBrownianDyadicTime_last,add_tsub_cancel_of_le hab]
  have hNested : ∀ k l, k ≤ l → ∀ j ≤ m k, ∃ i ≤ m l, t l i = t k j :=
    fun _ _ hkl _ hj => matrixBrownianShiftedDyadicTime_nested a _ hkl hj
  have hEnd : (b:ℝ) = (a:ℝ)+((b-a:ℝ≥0):ℝ) := by rw [← NNReal.coe_add,add_tsub_cancel_of_le hab]
  have hDense : ∀ s ∈ Icc (a:ℝ) b, ∀ δ > 0, ∃ k j, j ≤ m k ∧ dist (t k j:ℝ) s < δ := by
    intro s hs δ hδ
    rw [hEnd] at hs
    exact matrixBrownianShiftedDyadicTime_dense a (b-a) hs hδ
  have hMesh : ∀ k j, j < m k → ((t k (j+1):ℝ)-t k j) ≤ (↑(b-a:ℝ≥0):ℝ)/(2:ℝ)^k :=
    fun k j hj => (matrixBrownianShiftedDyadicTime_mesh a (b-a) hj).le
  have hDate (k j : ℕ) (hj : j < m k) : a ≤ t k j ∧ t k (j+1) ≤ b :=
    ⟨(hLeft k).symm.le.trans (ht k (Nat.zero_le j)),(ht k hj).trans_eq (hRight k)⟩
  have hDA (u : ℝ≥0) (i : ι) : Measurable[ℱ u] (fun w => r u w i) :=
    (measurable_pi_apply i).comp (hrA u)
  have hInt (k j : ℕ) (_ : j < m k) (i : ι) : AEMeasurable
      (fun w => ∫ s in (t k j:ℝ)..(t k (j+1):ℝ), r s w i) P := by
    have h := measurable_shortRange_timeIntegral_of_adapted ℱ (ht k (Nat.le_succ j))
      (fun s w => r s w i) (fun w => (hrC w i).continuousOn) (fun u => hDA u i)
    exact (h.mono (ℱ.le _) le_rfl).aemeasurable
  let B (k j : ℕ) := Δ (t k j) (t k (j+1))
  apply integral_dysonCluster_boundedPaths_stopped_ge hab t m ht hLeft hRight hNested hDense
    (tendsto_matrixBrownianShiftedDyadicTime_mesh (b-a)) hMesh G hGM hOpen x r B hx hxC
    (ae_of_all P fun w i => (hrC w i).continuousOn)
    (fun k j _ => ((hrA (t k j)).mono (ℱ.le _) le_rfl).aemeasurable) hInt hv hf hM hK hJ
    h₀ h₁ h₂ h₃ hrB hSafe
  · intro k j hj
    exact (hInc _ _ (ht k (Nat.le_succ j)) (hDate k j hj).1 (hDate k j hj).2).1
  · intro k j hj
    exact indepFun_dysonCluster_grid_active_of_filtration (ht k) (fun l => G (t k l)) j
      (fun l _ => hGA (t k l) ((hLeft k).symm.le.trans (ht k (Nat.zero_le l)))) (hxA (t k j))
      (hInc _ _ (ht k (Nat.le_succ j)) (hDate k j hj).1 (hDate k j hj).2).2
  · intro k j hj
    exact hPath _ _ (ht k (Nat.le_succ j)) (hDate k j hj).1 (hDate k j hj).2

end LevyProbe
