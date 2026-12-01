module

public import Gaussian.SpectralCenterRatePoleLimit
public import Gaussian.SpectralMeasureBulkCDFTimeModulus
public import Gaussian.SpectralMeasureQuantileTime

/-! The exact mixed classical center has continuous velocity including initial time. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A continuous function on a closed interval with a right derivative
limit on its interior has that same derivative within the interval
at its initial endpoint. -/
theorem hasDerivWithinAt_Icc_zero_of_initial_derivative_limit
    {f d : ℝ → ℝ} {T a : ℝ} (hC : ContinuousOn f (Icc 0 T))
    (hD : ∀ s ∈ Ioo 0 T, HasDerivAt f (d s) s)
    (hLim : Tendsto d (𝓝[Ioc 0 T] 0) (𝓝 a)) :
    HasDerivWithinAt f a (Icc 0 T) 0 := by
  have hSet : Icc (0 : ℝ) T \ {0} = Ioc 0 T := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1.lt_of_ne (Ne.symm hx.2),hx.1.2⟩
    · intro hx
      exact ⟨⟨hx.1.le,hx.2⟩,hx.1.ne'⟩
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  rw [hSet]
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLim ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx hxδ
  have hDiff : DifferentiableOn ℝ f (Ioo 0 x) :=
    fun s hs => (hD s ⟨hs.1,hs.2.trans_le hx.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,hSlope⟩ := exists_deriv_eq_slope' f hx.1
    (hC.mono (Icc_subset_Icc_right hx.2)) hDiff
  have hTmp : s ∈ Ioc 0 T := ⟨hs.1,hs.2.le.trans hx.2⟩
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]
    rw [Real.dist_eq,sub_zero,abs_of_pos hx.1] at hxδ
    exact hs.2.trans hxδ
  rw [← hSlope,(hD s ⟨hs.1,hs.2.trans_le hx.2⟩).deriv]
  exact hL hTmp hsδ

/-- The canonical positive-time mixed rank characteristic has a real
center rate that extends continuously through time zero. The full closed
time derivative is the negative of this rate, including at the left
endpoint as a right derivative. -/
theorem exists_mixed_center_velocity_closed_time
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T lo hi p : ℝ} (hT : 0 ≤ T)
    {E : ℝ → ℝ} {m : ℝ → ℝ → ℂ}
    (hWindow : ∀ t ∈ Ioc 0 T, E t ∈ Ioo lo hi)
    (hC : ContinuousOn (fun q : ℝ × ℝ => m q.1 q.2) (Ioc 0 T ×ˢ Ioo lo hi))
    (hM : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo lo hi, 0 < (m t e).im ∧
      spectralMeasureStieltjes μ ((e : ℂ)+(t : ℂ)*m t e) = m t e)
    (hRank : ∀ t ∈ Ioc 0 T, spectralMeasureFreeCDFAt μ t (E t:ℂ) (m t (E t)) = p)
    (hInit : Tendsto E (𝓝[Ioc 0 T] 0) (𝓝 (E 0))) {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B)
    (hPole : ∀ w ∈ Metric.ball (E 0:ℂ) R ∩ {z : ℂ | 0 < z.im},
      ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ B) :
    ∃ rate : ℝ → ℝ, ContinuousOn rate (Icc 0 T) ∧
      (∀ t ∈ Ioc 0 T, rate t = (m t (E t)).re) ∧
      Tendsto (fun t => (m t (E t)).re) (𝓝[Ioc 0 T] 0) (𝓝 (rate 0)) ∧
      ContinuousOn E (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt E (-(rate t)) (Icc 0 T) t := by
  let S := Ioc (0 : ℝ) T
  let m₁ := fun t => m t (E t)
  have hD (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt E (-(m₁ t).re) S t :=
    hasDerivWithinAt_spectralMeasureFreeCDFAt_quantile_time μ ht (fun _ h => h.1)
      hWindow hC (fun u hu e he => ⟨(hM u hu e he).1,(hM u hu e he).2.symm⟩)
      (fun u hu => (hRank u hu).trans (hRank t ht).symm)
  have hCE : ContinuousOn E S := fun t ht => (hD t ht).continuousWithinAt
  have hFullE : ContinuousOn E (Icc 0 T) := continuousOn_Icc_zero_of_initial_limit hT hCE hInit
  obtain ⟨m₀,hInitial,hEnd,hReal⟩ := exists_tendsto_physicalCenterRate_of_pole_bound μ hInit
    (fun t ht => (hM t ht _ (hWindow t ht)).1)
    (fun t ht => (hM t ht _ (hWindow t ht)).2) hR hB hPole
  let rate := fun t => if t = 0 then m₀.re else (m₁ t).re
  have hRate (t : ℝ) (ht : t ∈ S) : rate t = (m₁ t).re := ite_eq_right ht.1.ne'
  have hRate₀ : rate 0 = m₀.re := ite_eq_left rfl
  have hReal' : Tendsto (fun t => (m₁ t).re) (𝓝[S] 0) (𝓝 (rate 0)) := by rwa [hRate₀]
  have hCRate : ContinuousOn rate (Icc 0 T) := by
    apply continuousOn_Icc_zero_of_initial_limit hT
    · have hPair : ContinuousOn (fun t : ℝ => (t,E t)) S :=
        continuous_id.continuousOn.prodMk hCE
      have hM₁ : ContinuousOn m₁ S := hC.comp' hPair (fun t ht => ⟨ht,hWindow t ht⟩)
      exact (Complex.continuous_re.comp_continuousOn hM₁).congr hRate
    · apply hReal'.congr'
      exact Filter.mem_of_superset self_mem_nhdsWithin fun t ht => (hRate t ht).symm
  refine ⟨rate,hCRate,hRate,hReal',hFullE,?_⟩
  intro t ht
  rcases lt_or_eq_of_le ht.1 with ht'|ht₀
  · have htS : t ∈ S := ⟨ht',ht.2⟩
    rw [hRate t htS]
    refine (hD t htS).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin (s := Icc 0 T) (a := t),
      nhdsWithin_le_nhds (Ioi_mem_nhds ht')] with s hs hs'
    exact ⟨hs',hs.2⟩
  · subst t
    apply hasDerivWithinAt_Icc_zero_of_initial_derivative_limit hFullE
      (d := fun t => -(m₁ t).re) ?_ hReal'.neg
    intro u hu
    exact (hD u (Ioo_subset_Ioc_self hu)).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Ioc_self)

end LevyProbe
