module

public import Gaussian.ShortRangeBoundedWeightedPaths
public import Gaussian.ShortRangeCappedDrift
public import Gaussian.ShortRangePrefixCrossing

/-! Bounding a uniform weighted-energy excursion on the safe paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff Interval NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: an upper bound for the weighted drift on the
safe paths gives a maximal energy bound up to the first unsafe time. The energy itself is
included as an additional stopping criterion. The dyadic grids and the
measurability of the drift integrals follow from adaptedness and continuity. -/
theorem measure_shortRange_boundedWeightedPaths_prefixCrossing_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (T : ℝ≥0) (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x f d r : ℝ → ι → Ω → ℝ)
    (hxA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (x s i))
    (hfA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (f s i))
    (hdA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (d s i))
    (hrA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (r s i))
    (hxC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => x s i w))
    (hfC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => f s i w))
    (hdC : ∀ w i, Continuous (fun s => d s i w))
    (hrC : ∀ w i, Continuous (fun s => r s i w))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hg₀ : ∀ z, 0 ≤ g z)
    {M K σ q : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K) (hq : 0 < q)
    (hgB : ∀ z, |g z| ≤ M) (hg₁ : ∀ z, |deriv g z| ≤ M)
    (hg₂ : ∀ z, |deriv (deriv g) z| ≤ M) (hg₃ : ∀ z, |iteratedDeriv 3 g z| ≤ M)
    (hfB : ∀ s i w, |f s i w| ≤ M)
    (hdB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (0:ℝ) T → |d s i w| ≤ M)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (0:ℝ) T → |r s i w| ≤ M)
    (hDF : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      f b i w-f a i w = ∫ s in (a:ℝ)..b, d s i w)
    (hDX : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      x b i w-x a i w = σ*(B i b w-B i a w) + ∫ s in (a:ℝ)..b, r s i w) :
    let E (s : ℝ) (w : Ω) := ∑ i, g (x s i w)*(f s i w)^2
    let drift (s : ℝ) (w : Ω) := ∑ i, (2*g (x s i w)*f s i w*d s i w +
      (f s i w)^2*(deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2))
    (∀ s ∈ Icc (0:ℝ) T, ∀ᵐ w ∂P, w ∈ G s → drift s w ≤ K*E s w) →
    P {w | ∃ u ∈ Icc (0:ℝ) T, q < E u w ∧ ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} ≤
      ENNReal.ofReal (Real.exp (K*(T:ℝ))*(∫ w, E 0 w ∂P)/q) := by
  classical
  intro E drift hDrift
  let t (k j : ℕ) := matrixBrownianShiftedDyadicTime 0 T k j
  let m (k : ℕ) := 2^k
  let H (s : ℝ) := G s ∩ {w | E s w ≤ q}
  have ht (k : ℕ) : Monotone (t k) := monotone_matrixBrownianShiftedDyadicTime 0 T k
  have ht₀ (k : ℕ) : t k 0 = 0 := by simp [t,matrixBrownianShiftedDyadicTime]
  have ht₁ (k : ℕ) : t k (m k) = T := by simp [t,m,matrixBrownianShiftedDyadicTime]
  have htn (k l : ℕ) (hkl : k ≤ l) (j : ℕ) (hj : j ≤ m k) :
      ∃ i ≤ m l, t l i = t k j := matrixBrownianShiftedDyadicTime_nested 0 T hkl hj
  have htd (u : ℝ) (hu : u ∈ Icc ((0 : ℝ≥0):ℝ) T) (δ : ℝ) (hδ : 0 < δ) :
      ∃ k j, j ≤ m k ∧ dist (t k j : ℝ) u < δ :=
    matrixBrownianShiftedDyadicTime_dense 0 T (by simpa only [NNReal.coe_zero,zero_add] using hu) hδ
  have htL {k j : ℕ} (hj : j < m k) : t k j ≤ t k (j+1) := ht k (Nat.le_succ j)
  have htR {k j : ℕ} (hj : j < m k) : t k (j+1) ≤ T :=
    (ht k (Nat.succ_le_of_lt hj)).trans_eq (ht₁ k)
  have hE₀ (s : ℝ) (w : Ω) : 0 ≤ E s w :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hg₀ _) (sq_nonneg _)
  have hEC : ∀ᵐ w ∂P, Continuous (fun s => E s w) := by
    filter_upwards [hxC,hfC] with w hxw hfw
    exact continuous_finsetSum _ fun i _ => (hg.continuous.comp (hxw i)).mul ((hfw i).pow 2)
  have hEM (s : ℝ≥0) : Measurable[ℱ s] (E s) := by
    exact Finset.measurable_fun_sum _ fun i _ =>
      (hg.continuous.measurable.comp (hxA s i)).mul ((hfA s i).pow_const 2)
  have hHM (s : ℝ≥0) : MeasurableSet[ℱ s] (H s) :=
    (hG s).inter (measurableSet_le (hEM s) measurable_const)
  have hHO : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ H s} := by
    filter_upwards [hOpen,hEC] with w hGo hEw
    have hEq : {s : ℝ | w ∉ H s} = {s : ℝ | w ∉ G s} ∪ {s : ℝ | q < E s w} := by
      ext s
      simp only [H,mem_inter_iff,not_and_or,mem_union,mem_ofPred_eq,not_le]
    rw [hEq]
    exact hGo.union (isOpen_lt continuous_const hEw)
  have hDI (D : ℝ → ι → Ω → ℝ)
      (hD : ∀ s : ℝ≥0, ∀ i, Measurable[ℱ s] (D s i))
      (hc : ∀ w i, Continuous (fun s => D s i w))
      (k j : ℕ) (hj : j < m k) (i : ι) :
      AEMeasurable (fun w => ∫ s in (t k j:ℝ)..(t k (j+1):ℝ), D s i w) P :=
    ((measurable_shortRange_timeIntegral_of_adapted ℱ (htL hj) (fun s => D s i)
      (fun w => (hc w i).continuousOn) (fun s => hD s i)).mono (ℱ.le _) le_rfl).aemeasurable
  have hStop := integral_shortRange_boundedWeightedPaths_stopped_le (a := 0) (b := T) hB zero_le t m
    ht ht₀ ht₁ htn htd (tendsto_matrixBrownianShiftedDyadicTime_mesh T)
    (fun k j hj => (matrixBrownianShiftedDyadicTime_mesh 0 T hj).le) H hHM hHO
    x f d r hxA hfA (hxC.mono fun _ hw i => (hw i).continuousOn)
    (hfC.mono fun _ hw i => (hw i).continuousOn)
    (ae_of_all P fun w i => (hdC w i).continuousOn) (ae_of_all P fun w i => (hrC w i).continuousOn)
    (fun k j _ i => ((hdA (t k j) i).mono (ℱ.le _) le_rfl).aemeasurable)
    (fun k j _ i => ((hrA (t k j) i).mono (ℱ.le _) le_rfl).aemeasurable) (hDI d hdA hdC) (hDI r hrA hrC)
    hg hg₀ hM hK hgB hg₁ hg₂ hg₃ hfB hdB hrB
    (fun k j hj i => hDF _ _ (htL hj) (htR hj) i)
    (fun k j hj i => hDX _ _ (htL hj) (htR hj) i)
    (fun s hs => (hDrift s hs).mono fun _ hw hs' => hw hs'.1)
  let τ (w : Ω) := sInf ((Icc (0:ℝ) T ∩ {s | w ∉ G s ∨ q < E s w}) ∪ {(T:ℝ)})
  have hτ (w : Ω) :
      sInf ((Icc (0:ℝ) T ∩ {s | w ∉ H s}) ∪ {(T:ℝ)}) = τ w := by
    unfold τ
    congr 1
    ext s
    simp only [H,mem_union,mem_inter_iff,mem_ofPred_eq,not_and_or,not_le]
  simp only [NNReal.coe_zero,sub_zero,hτ] at hStop
  exact measure_shortRange_prefixEnergy_crossing_le G E hq hE₀
    (hEC.mono fun _ hc => hc.continuousOn) hStop.1 hStop.2

/-- `universalityperturbation2`: an upper bound for the weighted drift on the
safe paths gives a maximal energy bound on those paths. The energy itself is
included as an additional stopping criterion. The dyadic grids and the
measurability of the drift integrals follow from adaptedness and continuity. -/
theorem measure_shortRange_boundedWeightedPaths_safeCrossing_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (T : ℝ≥0) (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x f d r : ℝ → ι → Ω → ℝ)
    (hxA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (x s i))
    (hfA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (f s i))
    (hdA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (d s i))
    (hrA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (r s i))
    (hxC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => x s i w))
    (hfC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => f s i w))
    (hdC : ∀ w i, Continuous (fun s => d s i w))
    (hrC : ∀ w i, Continuous (fun s => r s i w))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hg₀ : ∀ z, 0 ≤ g z)
    {M K σ q : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K) (hq : 0 < q)
    (hgB : ∀ z, |g z| ≤ M) (hg₁ : ∀ z, |deriv g z| ≤ M)
    (hg₂ : ∀ z, |deriv (deriv g) z| ≤ M) (hg₃ : ∀ z, |iteratedDeriv 3 g z| ≤ M)
    (hfB : ∀ s i w, |f s i w| ≤ M)
    (hdB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (0:ℝ) T → |d s i w| ≤ M)
    (hrB : ∀ᵐ w ∂P, ∀ i s, s ∈ Icc (0:ℝ) T → |r s i w| ≤ M)
    (hDF : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      f b i w-f a i w = ∫ s in (a:ℝ)..b, d s i w)
    (hDX : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      x b i w-x a i w = σ*(B i b w-B i a w) + ∫ s in (a:ℝ)..b, r s i w) :
    let E (s : ℝ) (w : Ω) := ∑ i, g (x s i w)*(f s i w)^2
    let drift (s : ℝ) (w : Ω) := ∑ i, (2*g (x s i w)*f s i w*d s i w +
      (f s i w)^2*(deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2))
    (∀ s ∈ Icc (0:ℝ) T, ∀ᵐ w ∂P, w ∈ G s → drift s w ≤ K*E s w) →
    P {w | (∀ s ∈ Icc (0:ℝ) T, w ∈ G s) ∧ ∃ s ∈ Icc (0:ℝ) T, q < E s w} ≤
      ENNReal.ofReal (Real.exp (K*(T:ℝ))*(∫ w, E 0 w ∂P)/q) := by
  intro E drift hDrift
  refine (measure_mono ?_).trans (measure_shortRange_boundedWeightedPaths_prefixCrossing_le
    hB T G hG hOpen x f d r hxA hfA hdA hrA hxC hfC hdC hrC
    hg hg₀ hM hK hq hgB hg₁ hg₂ hg₃ hfB hdB hrB hDF hDX hDrift)
  rintro w ⟨hSafe,u,hu,hCross⟩
  exact ⟨u,hu,hCross,fun s hs => hSafe s (Icc_subset_Icc_right hu.2 hs)⟩

end LevyProbe
