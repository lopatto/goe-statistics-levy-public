module

public import Gaussian.ShortRangeIntegratedGridResidual
public import Gaussian.ShortRangeWeightedStoppedGrid
public import Gaussian.ShortRangeGridExitLimit
public import Gaussian.ShortRangeStoppedExpectationLimit

/-! The expected stopped weighted energy of bounded integrated Dyson-type paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff Interval NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: if the weighted drift is bounded by `K` times the
energy before the first violation of the safe conditions, the expected stopped
energy is bounded by its initial expectation times the corresponding exponential.
The positions have Brownian increments with bounded continuous drift and the
amplitudes have bounded continuous derivatives. The safe condition has open violations
along each path. -/
theorem integral_shortRange_boundedWeightedPaths_stopped_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    {a b : ℝ≥0} (hab : a ≤ b) (t : ℕ → ℕ → ℝ≥0) (m : ℕ → ℕ)
    (ht : ∀ k, Monotone (t k)) (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    (hNested : ∀ k l, k ≤ l → ∀ j ≤ m k, ∃ i ≤ m l, t l i = t k j)
    (hDense : ∀ u ∈ Icc (a:ℝ) b, ∀ δ > 0, ∃ k j, j ≤ m k ∧ dist (t k j : ℝ) u < δ)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → ((t k (j+1):ℝ)-t k j) ≤ μ k)
    (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x f d r : ℝ → ι → Ω → ℝ)
    (hxA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (x s i))
    (hfA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (f s i))
    (hxC : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun s => x s i w) (Icc (a:ℝ) b))
    (hfC : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun s => f s i w) (Icc (a:ℝ) b))
    (hdC : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun s => d s i w) (Icc (a:ℝ) b))
    (hrC : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun s => r s i w) (Icc (a:ℝ) b))
    (hdM : ∀ k j, j < m k → ∀ i, AEMeasurable (d (t k j) i) P)
    (hrM : ∀ k j, j < m k → ∀ i, AEMeasurable (r (t k j) i) P)
    (hdI : ∀ k j, j < m k → ∀ i, AEMeasurable
      (fun w => ∫ s in (t k j : ℝ)..(t k (j+1) : ℝ), d s i w) P)
    (hrI : ∀ k j, j < m k → ∀ i, AEMeasurable
      (fun w => ∫ s in (t k j : ℝ)..(t k (j+1) : ℝ), r s i w) P)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hg₀ : ∀ z, 0 ≤ g z)
    {M K σ : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K)
    (hgB : ∀ z, |g z| ≤ M) (hg₁ : ∀ z, |deriv g z| ≤ M)
    (hg₂ : ∀ z, |deriv (deriv g) z| ≤ M) (hg₃ : ∀ z, |iteratedDeriv 3 g z| ≤ M)
    (hfB : ∀ s i w, |f s i w| ≤ M)
    (hdB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (a:ℝ) b → |d s i w| ≤ M)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (a:ℝ) b → |r s i w| ≤ M) :
    let τ (w : Ω) := sInf ((Icc (a:ℝ) b ∩ {s | w ∉ G s}) ∪ {(b:ℝ)})
    let E (s : ℝ) (w : Ω) := ∑ i, g (x s i w)*(f s i w)^2
    let drift (s : ℝ) (w : Ω) := ∑ i, (2*g (x s i w)*f s i w*d s i w +
      (f s i w)^2*(deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2))
    let V (k j : ℕ) (i : ι) (w : Ω) := ∫ s in (t k j : ℝ)..(t k (j+1) : ℝ), d s i w
    let A (k j : ℕ) (i : ι) (w : Ω) := ∫ s in (t k j : ℝ)..(t k (j+1) : ℝ), r s i w
    (∀ k j, j < m k → ∀ i, ∀ᵐ w ∂P, f (t k (j+1)) i w - f (t k j) i w = V k j i w) →
    (∀ k j, j < m k → ∀ i, ∀ᵐ w ∂P, x (t k (j+1)) i w - x (t k j) i w =
      σ*(B i (t k (j+1)) w-B i (t k j) w) + A k j i w) →
    (∀ s ∈ Icc (a:ℝ) b, ∀ᵐ w ∂P, w ∈ G s → drift s w ≤ K*E s w) →
    Integrable (fun w => E (τ w) w) P ∧
      (∫ w, E (τ w) w ∂P) ≤ Real.exp (K*((b:ℝ)-a)) * (∫ w, E a w ∂P) := by
  classical
  intro τ E drift V A hFInc hXInc hDrift
  let δ (k j : ℕ) := (t k (j+1) : ℝ)-t k j
  let Δ (k j : ℕ) (i : ι) (w : Ω) := B i (t k (j+1)) w-B i (t k j) w
  let R (k j : ℕ) (i : ι) (w : Ω) := shortRangeWeightedStepResidual (δ k j)
    (V k j i w) (d (t k j) i w) (σ*Δ k j i w) (A k j i w) (r (t k j) i w)
  let e (k : ℕ) := 2*M^3 * ∑ i, ∫ w, ∑ j ∈ Finset.range (m k), R k j i w ∂P
  let jStop (k : ℕ) (w : Ω) := dysonGridStopIndex (fun j => w ∈ G (t k j)) (m k)
  let S (k : ℕ) (w : Ω) := (t k (jStop k w) : ℝ)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hT (k : ℕ) : Monotone (fun j => (t k j:ℝ)) := fun _ _ hij => by exact_mod_cast ht k hij
  have hGrid (k j : ℕ) (hj : j ≤ m k) : (t k j:ℝ) ∈ Icc (a:ℝ) b := by
    constructor
    · simpa only [hLeft k] using hT k (Nat.zero_le j)
    · simpa only [hRight k] using hT k hj
  have hdBi (i : ι) : ∀ᵐ w ∂P, ∀ s ∈ Icc (a:ℝ) b, |d s i w| ≤ M :=
    hdB.mono fun _ hx s hs => hx i s hs
  have hrBi (i : ι) : ∀ᵐ w ∂P, ∀ s ∈ Icc (a:ℝ) b, |r s i w| ≤ M :=
    hrB.mono fun _ hx s hs => hx i s hs
  have hDInt (k j : ℕ) (hj : j < m k) (i : ι) : Integrable (V k j i) P ∧ Integrable (d (t k j) i) P :=
    integrable_shortRange_grid_time_drift (fun s => d s i) t m ht hLeft hRight (hdBi i)
      (fun k j hj => hdM k j hj i) (fun k j hj => hdI k j hj i) k j hj
  have hRInt (k j : ℕ) (hj : j < m k) (i : ι) : Integrable (A k j i) P ∧ Integrable (r (t k j) i) P :=
    integrable_shortRange_grid_time_drift (fun s => r s i) t m ht hLeft hRight (hrBi i)
      (fun k j hj => hrM k j hj i) (fun k j hj => hrI k j hj i) k j hj
  have hVBound (k j : ℕ) (hj : j < m k) (i : ι) : ∀ᵐ w ∂P, |V k j i w| ≤ M*δ k j :=
    abs_shortRange_boundedTimeIntegral_grid t m ht hLeft hRight (fun s => d s i) (hdBi i) k j hj
  have hABound (k j : ℕ) (hj : j < m k) (i : ι) : ∀ᵐ w ∂P, |A k j i w| ≤ M*δ k j :=
    abs_shortRange_boundedTimeIntegral_grid t m ht hLeft hRight (fun s => r s i) (hrBi i) k j hj
  have hRcell (k j : ℕ) (hj : j < m k) (i : ι) : Integrable (R k j i) P :=
    integrable_shortRangeWeightedStepResidual (hB i).toIsPreBrownianReal (ht k (Nat.le_succ j))
      σ (δ k j) (V k j i) (d (t k j) i) (A k j i) (r (t k j) i)
      (hDInt k j hj i).1 (hDInt k j hj i).2 (hRInt k j hj i).2 (hrI k j hj i) (hABound k j hj i)
  have heCell (i : ι) : Tendsto (fun k => ∫ w, ∑ j ∈ Finset.range (m k), R k j i w ∂P) atTop (𝓝 0) :=
    tendsto_integral_sum_shortRangeIntegratedGridResidual (hB i).toIsPreBrownianReal
      hab t m ht hLeft hRight hμ hMesh (fun s => d s i) (fun s => r s i) hM₀
      (hdC.mono fun _ hc => hc i) (hrC.mono fun _ hc => hc i) (hdBi i) (hrBi i)
      (fun k j hj => hdM k j hj i) (fun k j hj => hrM k j hj i) (fun k j hj => hdI k j hj i) (fun k j hj => hrI k j hj i)
  have he : Tendsto e atTop (𝓝 0) := by
    have hu := tendsto_finsetSum Finset.univ (fun i _ => heCell i)
    simpa only [e,Finset.sum_const_zero,mul_zero] using hu.const_mul (2*M^3)
  have hE (k : ℕ) : (∫ w, E (S k w) w ∂P) ≤
      Real.exp (K*((b:ℝ)-a)) * ((∫ w, E a w ∂P) + e k) := by
    let Rraw (j : ℕ) (i : ι) (w : Ω) := shortRangeWeightedStepResidual (δ k j)
      (f (t k (j+1)) i w-f (t k j) i w) (d (t k j) i w) (σ*Δ k j i w) (A k j i w) (r (t k j) i w)
    have hRawEq : (∑ j ∈ Finset.range (m k), ∫ w, ∑ i, 2*M^3*Rraw j i w ∂P) = e k := by
      calc
        _ = ∑ j ∈ Finset.range (m k), ∫ w, ∑ i, 2*M^3*R k j i w ∂P := by
          apply Finset.sum_congr rfl
          intro j hj
          apply integral_congr_ae
          have hF := ae_all_iff.2 (hFInc k j (Finset.mem_range.mp hj))
          filter_upwards [hF] with w hw
          exact Finset.sum_congr rfl fun i _ => by simp only [Rraw,R,hw i]
        _ = 2*M^3 * ∑ j ∈ Finset.range (m k), ∑ i, ∫ w, R k j i w ∂P := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          simp_rw [← Finset.mul_sum]
          rw [integral_const_mul,integral_finsetSum]
          exact fun i _ => hRcell k j (Finset.mem_range.mp hj) i
        _ = _ := by
          rw [Finset.sum_comm]
          unfold e
          congr 1
          exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _
            (fun j hj => hRcell k j (Finset.mem_range.mp hj) i)).symm
    have hAmp (j : ℕ) (hj : j < m k) (i : ι) : ∀ᵐ w ∂P,
        |f (t k (j+1)) i w-f (t k j) i w| ≤ M*δ k j := by
      filter_upwards [hFInc k j hj i,hVBound k j hj i] with w he hw
      rw [he]
      exact hw
    have hGridE := shortRange_weightedStoppedGrid_expectation_le hB (t k) (ht k) (m k)
      (fun j => G (t k j)) (fun j => hG (t k j))
      (fun j => x (t k j)) (fun j => f (t k j)) (fun j => d (t k j)) (fun j => r (t k j)) (A k)
      (fun j => hxA (t k j)) (fun j => hfA (t k j))
      (fun j hj i => (hDInt k j hj i).2) (fun j hj i => (hRInt k j hj i).2) (hrI k)
      hg hg₀ hM hK hgB hg₁ hg₂ hg₃ (fun j i => hfB (t k j) i)
      hAmp (hABound k) (hXInc k) (fun j hj => (hDrift (t k j) (hGrid k j hj.le)).mono
        (fun w hd hs => hd (hs j le_rfl)))
    change (∫ w, E (S k w) w ∂P) ≤ Real.exp (K*((t k (m k):ℝ)-t k 0)) *
      ((∫ w, E (t k 0) w ∂P) + ∑ j ∈ Finset.range (m k), ∫ w, ∑ i, 2*M^3*Rraw j i w ∂P) at hGridE
    simpa only [hRawEq,hLeft k,hRight k] using hGridE
  have hτ : ∀ᵐ w ∂P, τ w ∈ Icc (a:ℝ) b := ae_of_all _ fun w => by
    let J := (Icc (a:ℝ) b ∩ {s | w ∉ G s}) ∪ ({(b:ℝ)}:Set ℝ)
    have hbJ : (b:ℝ) ∈ J := Or.inr rfl
    have hl : ∀ s ∈ J, (a:ℝ) ≤ s := by
      intro s hs
      rcases hs with hs | hs
      · exact hs.1.1
      · simpa only [mem_singleton_iff.mp hs] using show (a:ℝ) ≤ b by exact_mod_cast hab
    exact ⟨le_csInf ⟨b,hbJ⟩ hl,csInf_le ⟨a,hl⟩ hbJ⟩
  have hStop : ∀ᵐ w ∂P, Tendsto (fun k => S k w) atTop (𝓝 (τ w)) := by
    filter_upwards [hOpen] with w hw
    have h := tendsto_dysonGridExit_of_isOpen (by exact_mod_cast hab) hw (fun k j => (t k j:ℝ)) m hT
      (fun k => congrArg NNReal.toReal (hLeft k)) (fun k => congrArg NNReal.toReal (hRight k))
      (fun k l hkl j hj => by obtain ⟨i,hi,he⟩ := hNested k l hkl j hj
                              exact ⟨i,hi,congrArg NNReal.toReal he⟩) hDense
    simpa only [S,jStop,τ,mem_ofPred_eq,not_not] using h
  have hECont : ∀ᵐ w ∂P, ContinuousOn (fun s => E s w) (Icc (a:ℝ) b) := by
    filter_upwards [hxC,hfC] with w hxc hfc
    exact continuousOn_finsetSum _ fun i _ =>
      (hg.continuous.comp_continuousOn (hxc i)).mul ((hfc i).pow 2)
  have hCap : ∀ᵐ w ∂P, ∀ s ∈ Icc (a:ℝ) b, ‖E s w‖ ≤ (Fintype.card ι:ℝ)*M^3 := by
    refine ae_of_all _ fun w s hs => ?_
    have hn : 0 ≤ E s w := Finset.sum_nonneg fun i _ => mul_nonneg (hg₀ _) (sq_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    unfold E
    calc
      _ ≤ ∑ _ : ι, M^3 := by
        apply Finset.sum_le_sum
        intro i _
        have hSq : (f s i w)^2 ≤ M^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hfB s i w) 2
        exact (mul_le_mul ((le_abs_self _).trans (hgB _)) hSq (sq_nonneg _) hM₀).trans_eq (by ring)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hS : ∀ᵐ w ∂P, ∀ k, S k w ∈ Icc (a:ℝ) b :=
    ae_of_all _ fun w k => hGrid k (jStop k w) (dysonGridStopIndex_le _ _)
  have hMeas (k : ℕ) : AEStronglyMeasurable (fun w => E (S k w) w) P := by
    have hm (j : ℕ) : Measurable (E (t k j)) := Finset.measurable_fun_sum _ fun i _ =>
      (hg.continuous.measurable.comp ((hxA (t k j) i).mono (ℱ.le _) le_rfl)).mul
        (((hfA (t k j) i).mono (ℱ.le _) le_rfl).pow_const 2)
    have hmStop := measurable_dysonGridStoppedValue (fun j => G (t k j))
      (fun j => ℱ.le _ _ (hG (t k j))) (m k) (m k) (fun j => E (t k j)) hm
    convert hmStop.aestronglyMeasurable using 1
    funext w
    change E (t k (jStop k w)) w = E (t k (min (m k) (jStop k w))) w
    rw [min_eq_right (dysonGridStopIndex_le _ _)]
  have hSampleLimit : ∀ᵐ w ∂P, Tendsto (fun k => E (S k w) w) atTop (𝓝 (E (τ w) w)) := by
    filter_upwards [hECont,hStop,hτ,hS] with w hc hstop ht hs
    exact (hc (τ w) ht).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hstop,Eventually.of_forall hs⟩)
  have hStoppedCap : ∀ᵐ w ∂P, ‖E (τ w) w‖ ≤ (Fintype.card ι:ℝ)*M^3 := by
    filter_upwards [hCap,hτ] with w hb ht
    exact hb _ ht
  have hStoppedInt : Integrable (fun w => E (τ w) w) P :=
    (integrable_const ((Fintype.card ι:ℝ)*M^3)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hMeas hSampleLimit) hStoppedCap
  exact ⟨hStoppedInt,integral_shortRange_stopped_le_of_grid_limit hECont hCap hS hτ hStop hMeas he hE⟩

end LevyProbe
