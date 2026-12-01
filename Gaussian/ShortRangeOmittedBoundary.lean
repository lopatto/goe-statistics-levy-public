module

public import Gaussian.ShortRangeOmittedNearDensity

/-! The real-axis boundary version of the near-window term in LSY (3.60). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace LevyProbe

/-- Away from the pole, the tail integral converges to the unregularized tail as the
height tends down to zero. The quantitative Poisson estimate gives the convergence. -/
theorem tendsto_setIntegral_shortRangeRealResolvent_off_center
    (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    {L : ℝ} (hL : 0 < L) (E : ℝ) (hGap : ∀ x ∈ S, L ≤ |E-x|) :
    Tendsto (fun η => ∫ x in S, shortRangeRealResolvent η (E-x) ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in S, (E-x)⁻¹ ∂μ)) := by
  let P := ∫ x, shortRangePoisson L (E-x) ∂μ
  let M (η : ℝ) := 2*(η/L)*P
  have h0 : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hC : Continuous M := by unfold M; fun_prop
    have hM : M 0 = 0 := by simp [M]
    have hT : Tendsto M (𝓝[>] (0:ℝ)) (𝓝 (M 0)) := hC.continuousAt.continuousWithinAt
    simpa only [hM] using hT
  have hSmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η < L :=
    (eventually_lt_nhds hL).filter_mono nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h0 ε hε,eventually_mem_nhdsWithin,hSmall] with η hηb hp hηL
  rw [Real.dist_eq,sub_zero] at hηb
  rw [Real.dist_eq,abs_sub_comm]
  exact (abs_setIntegral_reciprocal_sub_realResolvent_le μ hS hp hηL.le E hGap).trans_lt
    ((le_abs_self _).trans_lt hηb)

/-- LSY (3.60) at the real boundary. The exterior reciprocal has an ordinary absolutely
convergent integral, while the uniform regularized interior bound controls the difference
from the physical boundary transform. -/
theorem abs_shortRangeBoundary_re_add_tail_le_of_near_bound
    (μ : Measure ℝ) [IsFiniteMeasure μ] {I : Set ℝ} (hI : MeasurableSet I)
    {L : ℝ} (hL : 0 < L) (E : ℝ) (hGap : ∀ x ∈ Iᶜ, L ≤ |E-x|)
    {m C : ℝ}
    (hBoundary : Tendsto (fun η : ℝ => (spectralMeasureStieltjes μ
      ((E:ℂ)+(η:ℂ)*Complex.I)).re) (𝓝[>] 0) (𝓝 m))
    (hNear : ∀ η > 0, |∫ x in I, shortRangeRealResolvent η (E-x) ∂μ| ≤ C) :
    |m+(∫ x in Iᶜ, (E-x)⁻¹ ∂μ)| ≤ C := by
  let Q := fun η : ℝ => (spectralMeasureStieltjes μ ((E:ℂ)+(η:ℂ)*Complex.I)).re
  let f (η : ℝ) := -(Q η)-(∫ x in Iᶜ, shortRangeRealResolvent η (E-x) ∂μ)
  let v := ∫ x in Iᶜ, (E-x)⁻¹ ∂μ
  have hOff := tendsto_setIntegral_shortRangeRealResolvent_off_center μ hI.compl hL E hGap
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (-m-v)) := hBoundary.neg.sub hOff
  have hC : IsClosed {z : ℝ | |z| ≤ C} := isClosed_le continuous_abs continuous_const
  have hF : ∀ᶠ η : ℝ in 𝓝[>] 0, f η ∈ {z : ℝ | |z| ≤ C} := by
    filter_upwards [eventually_mem_nhdsWithin] with η hη
    have hParts := (integral_shortRangeResolvent_parts μ hη E).1
    have hSplit := integral_add_compl hI (integrable_shortRangeRealResolvent μ hη E)
    have hEq : f η = ∫ x in I, shortRangeRealResolvent η (E-x) ∂μ := by
      unfold f Q
      rw [← hParts,← hSplit,add_sub_cancel_right]
    change |f η| ≤ C
    rw [hEq]
    exact hNear η hη
  have h := hC.mem_of_tendsto hf hF
  change |-m-v| ≤ C at h
  rwa [show -m-v = -(m+v) by ring,abs_neg] at h

/-- The explicit density and two window radii supply the interior estimate needed at
the physical real boundary. A density representation is only needed locally. -/
theorem abs_shortRangeBoundary_re_add_tail_le_of_density
    (μ : Measure ℝ) [IsFiniteMeasure μ] {L R K : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hK : 0 ≤ K) (E : ℝ) {ρ : ℝ → ℝ}
    (hρMeas : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x)
    (hρCont : ContinuousOn ρ (Icc (E-L) (E+R)))
    (hρRep : μ.restrict (Icc (E-L) (E+R)) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Icc (E-L) (E+R)))
    (hMod : ∀ x ∈ Icc (E-L) (E+R), |ρ x-ρ E| ≤ K*|x-E|) {m : ℝ}
    (hBoundary : Tendsto (fun η : ℝ => (spectralMeasureStieltjes μ
      ((E:ℂ)+(η:ℂ)*Complex.I)).re) (𝓝[>] 0) (𝓝 m)) :
    |m+(∫ x in (Icc (E-L) (E+R))ᶜ, (E-x)⁻¹ ∂μ)| ≤
      K*(L+R)+ρ E*(|L-R|/min L R) := by
  refine abs_shortRangeBoundary_re_add_tail_le_of_near_bound μ measurableSet_Icc
    (lt_min hL hR) E ?_ hBoundary ?_
  · intro x hx
    by_contra! h
    rw [abs_lt] at h
    exact hx (show x ∈ Icc (E-L) (E+R) from
      ⟨by linarith only [h.2,min_le_left L R],by linarith only [h.1,min_le_right L R]⟩)
  · intro η hη
    let I := Icc (E-L) (E+R)
    let f (x : ℝ) := shortRangeRealResolvent η (E-x)
    have hηEq : (∫ x in I, f x ∂μ) = ∫ x in E-L..E+R, ρ x*f x := by
      rw [hρRep]
      have hD := setIntegral_withDensity_eq_setIntegral_toReal_smul
        (μ:=volume) (hρMeas.ennreal_ofReal)
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f (show MeasurableSet I from measurableSet_Icc)
      simp only [ENNReal.toReal_ofReal (hρPos _),smul_eq_mul] at hD
      rw [hD]
      have hab : E-L ≤ E+R := by linarith only [hL,hR]
      rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    change |∫ x in I, f x ∂μ| ≤ _
    rw [hηEq]
    exact abs_intervalIntegral_density_mul_realResolvent_le hη hL hR hK E hρCont (hρPos E) hMod

end LevyProbe
