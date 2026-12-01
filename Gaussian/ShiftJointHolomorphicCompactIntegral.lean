module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.ProperSpace

/-! A compact inner contour preserves holomorphy in its outer parameter. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

private theorem measurable_deriv_open_section
    {Ω : Type*} [MeasurableSpace Ω] {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → Ω → ℂ} (hm : ∀ z ∈ U, Measurable (F z))
    (hF : ∀ w z, z ∈ U → DifferentiableAt ℂ (fun x => F x w) z)
    {z : ℂ} (hz : z ∈ U) :
    Measurable (fun w => deriv (fun x => F x w) z) := by
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let step (n : ℕ) : ℂ := Complex.ofReal ((r/2)*(1/((n:ℝ)+1)))
  have hStep₀ : Tendsto step atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h' : Tendsto (fun n : ℕ => (r/2)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using h₀.const_mul (r/2)
    have h₁ := (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.comp h'
    change Tendsto step atTop (𝓝 (Complex.ofReal 0)) at h₁
    simpa only [Complex.ofReal_zero] using h₁
  have hStepNe (n : ℕ) : step n ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hStep : Tendsto step atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hStep₀,Eventually.of_forall hStepNe⟩
  let Q (n : ℕ) (w : Ω) := (step n)⁻¹*(F (z+step n) w-F z w)
  refine measurable_of_tendsto_metrizable (f := Q) (fun n => ?_) (tendsto_pi_nhds.2 fun w => ?_)
  · have hdist : dist (z+step n) z < r := by
      rw [dist_eq_norm,add_sub_cancel_left,show ‖step n‖ = (r/2)*(1/((n:ℝ)+1)) by
        unfold step
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]]
      apply lt_of_le_of_lt _ (half_lt_self hr)
      exact mul_le_of_le_one_right (half_pos hr).le
        ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    exact ((hm (z+step n) (hBall (Metric.mem_ball.mpr hdist))).sub (hm z hz)).const_mul _
  · have h := ((hF w z hz).hasDerivAt.tendsto_slope_zero).comp hStep
    change Tendsto (fun n => (step n)⁻¹ • (F (z+step n) w-F z w)) atTop
      (𝓝 (deriv (fun x => F x w) z)) at h
    simpa only [Q,smul_eq_mul] using h

private theorem differentiableOn_integral_mul_of_joint_of_forall_mem
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {F : ℂ → ℂ → ℂ} (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℂ} (hg : Measurable g)
    (hAll : ∀ w, g w ∈ K) {W : Ω → ℂ} (hW : Integrable W μ) :
    DifferentiableOn ℂ (fun z => ∫ w, W w*F z (g w) ∂μ) U := by
  let Q (p : ℂ × ℂ) := F p.1 p.2
  let G (w : Ω) : K := ⟨g w,hAll w⟩
  have hG : Measurable G := hg.subtype_mk
  have hMeas (z : ℂ) (hz : z ∈ U) : Measurable (fun w => F z (g w)) := by
    have hC : ContinuousOn (fun y => F z y) K :=
      hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hz,hKV hy⟩)
    exact hC.domRestrict.measurable.comp hG
  have hDiff (w : Ω) (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ (fun x => F x (g w)) z := by
    have hX : (z,g w) ∈ U ×ˢ V := ⟨hz,hKV (hAll w)⟩
    have hD : DifferentiableAt ℂ Q (z,g w) := (hF (z,g w) hX).differentiableAt ((hU.prod hV).mem_nhds hX)
    have hArg : DifferentiableAt ℂ (fun x : ℂ => (x,g w)) z :=
      differentiableAt_id.prodMk (differentiableAt_const (g w))
    exact hD.comp z hArg
  intro z hz
  obtain ⟨r,hr,hRoom⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let a := r/4
  let S := Metric.ball z a
  let R := Metric.closedBall z (r/2)
  have ha : 0 < a := by unfold a; positivity
  have hR : R ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hRoom
  have hS : S ∈ 𝓝 z := Metric.ball_mem_nhds _ ha
  have hzR : z ∈ R := Metric.mem_closedBall_self (half_pos hr).le
  have hDisc (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ Metric.closedBall x a) : y ∈ R := by
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_closedBall.mp hy
    apply Metric.mem_closedBall.mpr
    have hAdd := dist_triangle y x z
    unfold a at hx' hy'
    linarith only [hAdd,hx',hy']
  let H (x : ℂ) (w : Ω) := W w*F x (g w)
  let H' (x : ℂ) (w : Ω) := W w*deriv (fun v => F v (g w)) x
  have hRR : IsCompact (R ×ˢ K) := (isCompact_closedBall _ _).prod hK
  obtain ⟨B,hB⟩ := hRR.exists_bound_of_continuousOn (hF.continuousOn.mono (Set.prod_mono hR hKV))
  have hH₀ : Integrable (H z) μ := hW.mul_bdd ((hMeas z hz).aestronglyMeasurable)
    (ae_of_all _ fun w => hB (z,g w) ⟨hzR,hAll w⟩)
  have hH_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (H x) μ :=
    (show ∀ᶠ x in 𝓝 z, x ∈ U from hU.mem_nhds hz).mono (fun x hx =>
      hW.aestronglyMeasurable.mul ((hMeas x hx).aestronglyMeasurable))
  have hH'_meas : AEStronglyMeasurable (H' z) μ :=
    hW.aestronglyMeasurable.mul ((measurable_deriv_open_section hU hMeas hDiff hz).aestronglyMeasurable)
  have hBound : ∀ᵐ w ∂μ, ∀ x ∈ S, ‖H' x w‖ ≤ (B/a)*‖W w‖ := by
    refine ae_of_all _ fun w x hx => ?_
    let P (v : ℂ) := F v (g w)
    have hP : DifferentiableOn ℂ P (Metric.closedBall x a) :=
      fun y hy => (hDiff w y (hR (hDisc x hx y hy))).differentiableWithinAt
    have hD : DiffContOnCl ℂ P (Metric.ball x a) := by
      refine ⟨hP.mono Metric.ball_subset_closedBall,?_⟩
      rw [closure_ball x ha.ne']
      exact hP.continuousOn
    have hD' : ‖deriv P x‖ ≤ B/a :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ha hD (fun y hy =>
        hB (y,g w) ⟨hDisc x hx y (Metric.sphere_subset_closedBall hy),hAll w⟩)
    unfold H'
    rw [norm_mul,mul_comm (B/a)]
    exact mul_le_mul_of_nonneg_left hD' (norm_nonneg _)
  have hDeriv : ∀ᵐ w ∂μ, ∀ x ∈ S, HasDerivAt (fun y => H y w) (H' x w) x := by
    refine ae_of_all _ fun w x hx => ?_
    have hX : x ∈ U := hR (hDisc x hx x (Metric.mem_closedBall_self ha.le))
    exact ((hDiff w x hX).hasDerivAt).const_mul (W w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := H) (F' := H') hS
    hH_meas hH₀ hH'_meas hBound (hW.norm.const_mul (B/a)) hDeriv).2.differentiableAt.differentiableWithinAt

/-- Joint holomorphy on two open sets passes to the exact weighted
Bochner integral in the inner variable when its law is supported on
a compact subset of the second open set. -/
theorem differentiableOn_integral_mul_of_joint_compact
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKn : K.Nonempty) (hKV : K ⊆ V)
    {F : ℂ → ℂ → ℂ} (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ => F p.1 p.2) (U ×ˢ V))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℂ} (hg : Measurable g)
    (hSupport : ∀ᵐ w ∂μ, g w ∈ K) {W : Ω → ℂ} (hW : Integrable W μ) :
    DifferentiableOn ℂ (fun z => ∫ w, W w*F z (g w) ∂μ) U := by
  classical
  obtain ⟨a,ha⟩ := hKn
  let g' := (g ⁻¹' K).piecewise g (fun _ => a)
  have hg' : Measurable g' :=
    Measurable.piecewise (hK.isClosed.measurableSet.preimage hg) hg measurable_const
  have hAll (w : Ω) : g' w ∈ K := by
    by_cases hw : g w ∈ K
    · have hw' : w ∈ g ⁻¹' K := hw
      simpa only [g',piecewise_eq_of_mem _ _ _ hw'] using hw
    · have hw' : w ∉ g ⁻¹' K := hw
      simpa only [g',piecewise_eq_of_notMem _ _ _ hw'] using ha
  have hEq : (fun z => ∫ w, W w*F z (g w) ∂μ) = fun z => ∫ w, W w*F z (g' w) ∂μ := by
    funext z
    apply integral_congr_ae
    filter_upwards [hSupport] with w hw
    have hw' : w ∈ g ⁻¹' K := hw
    rw [show g' w = g w from piecewise_eq_of_mem _ _ _ hw']
  rw [hEq]
  exact differentiableOn_integral_mul_of_joint_of_forall_mem hU hV hK hKV hF hg' hAll hW

end LevyProbe
