module

public import Gaussian.ShiftWeightedHolomorphy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Operator.Prod

/-! Products of sample resolvents in two independent spectral arguments
are jointly holomorphic after the same ensemble expectation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology

namespace LevyProbe

private theorem norm_deriv_le_of_nonreal_height_floor
    {G : ℂ → ℂ} (hG : ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℂ G z)
    {e C : ℝ} (he : 0 < e)
    (hGcap : ∀ z : ℂ, e ≤ |z.im| → ‖G z‖ ≤ C)
    {z : ℂ} (hz : 2*e < |z.im|) :
    ‖deriv G z‖ ≤ C/e := by
  have hb : e ≤ |z.im|/2 := by linarith only [hz]
  have hfloor (v : ℂ) (hv : v ∈ Metric.closedBall z e) : e ≤ |v.im| :=
    hb.trans (half_abs_im_le_of_mem_closedBall (Metric.closedBall_subset_closedBall hb hv))
  have hD : DifferentiableOn ℂ G (Metric.closedBall z e) := fun v hv =>
    (hG v (abs_pos.mp (he.trans_le (hfloor v hv)))).differentiableWithinAt
  have hCl : DiffContOnCl ℂ G (Metric.ball z e) := by
    refine ⟨hD.mono Metric.ball_subset_closedBall,?_⟩
    rw [closure_ball z he.ne']
    exact hD.continuousOn
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he hCl
    (fun v hv => hGcap v (hfloor v (Metric.sphere_subset_closedBall hv)))

/-- If both holomorphic sections have a common square-integrable
sample envelope above every positive height, their averaged product
is jointly holomorphic on the nonreal spectral product. -/
theorem differentiableOn_integral_mul_two_nonreal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G : ℂ → Ω → ℂ}
    (hFm : ∀ z : ℂ, z.im ≠ 0 → Measurable (F z))
    (hGm : ∀ z : ℂ, z.im ≠ 0 → Measurable (G z))
    (hF : ∀ (w : Ω) (z : ℂ), z.im ≠ 0 → DifferentiableAt ℂ (fun v => F v w) z)
    (hG : ∀ (w : Ω) (z : ℂ), z.im ≠ 0 → DifferentiableAt ℂ (fun v => G v w) z)
    (hCap : ∀ e : ℝ, 0 < e → ∃ K : Ω → ℝ, MemLp K 2 μ ∧ (∀ w, 0 ≤ K w) ∧
      ∀ (w : Ω) (z : ℂ), e ≤ |z.im| → ‖F z w‖ ≤ K w ∧ ‖G z w‖ ≤ K w) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => ∫ w, F p.1 w*G p.2 w ∂μ)
      {p : ℂ × ℂ | p.1.im ≠ 0 ∧ p.2.im ≠ 0} := by
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := hp
  let e := min |p.1.im| |p.2.im|/4
  let S := {q : ℂ × ℂ | 2*e < |q.1.im| ∧ 2*e < |q.2.im|}
  have he : 0 < e := div_pos (lt_min (abs_pos.mpr hp₁) (abs_pos.mpr hp₂)) (by norm_num)
  have hS₁ : 2*e < |p.1.im| := by
    have h₁ := min_le_left |p.1.im| |p.2.im|
    unfold e
    linarith only [h₁,abs_pos.mpr hp₁]
  have hS₂ : 2*e < |p.2.im| := by
    have h₂ := min_le_right |p.1.im| |p.2.im|
    unfold e
    linarith only [h₂,abs_pos.mpr hp₂]
  have hS : S ∈ 𝓝 p := ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst).abs).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd).abs)).mem_nhds
      (show p ∈ S from ⟨hS₁,hS₂⟩)
  obtain ⟨K,hK,hK₀,hBound⟩ := hCap e he
  have hK₂ : Integrable (fun w => (K w)^2) μ := by
    simpa only [Real.norm_of_nonneg (hK₀ _)] using hK.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  let H (q : ℂ × ℂ) (w : Ω) := F q.1 w*G q.2 w
  let X (q : ℂ) (w : Ω) := deriv (fun v => F v w) q
  let Y (q : ℂ) (w : Ω) := deriv (fun v => G v w) q
  let D (q : ℂ × ℂ) (w : Ω) : (ℂ × ℂ) →L[ℂ] ℂ :=
    F q.1 w • (Y q.2 w • snd ℂ ℂ ℂ) + G q.2 w • (X q.1 w • fst ℂ ℂ ℂ)
  have he2 : e ≤ 2*e := by linarith only [he]
  have hNZ {z : ℂ} (hz : 2*e < |z.im|) : z.im ≠ 0 := abs_pos.mp (he.trans_le (he2.trans hz.le))
  have hMeas : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (H q) μ :=
    (show ∀ᶠ q in 𝓝 p, q ∈ S from hS).mono fun q hq =>
      ((hFm _ (hNZ hq.1)).mul (hGm _ (hNZ hq.2))).aestronglyMeasurable
  have hHI : Integrable (H p) μ := by
    refine hK₂.mono' ((hFm _ hp₁).mul (hGm _ hp₂)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [show (K w)^2 = K w*K w by ring,norm_mul]
    exact mul_le_mul ((hBound w _ (he2.trans hS₁.le)).1) ((hBound w _ (he2.trans hS₂.le)).2)
      (norm_nonneg _) (hK₀ w)
  have hDm : AEStronglyMeasurable (D p) μ := by
    unfold D
    exact (((hFm p.1 hp₁).smul ((measurable_deriv_nonreal_of_sections hGm hG hp₂).smul
      measurable_const)).add ((hGm p.2 hp₂).smul ((measurable_deriv_nonreal_of_sections hFm hF hp₁).smul
      measurable_const))).aestronglyMeasurable
  have hLocal : ∀ᵐ w ∂μ, ∀ q ∈ S, ‖D q w‖ ≤ (2/e)*(K w)^2 := by
    refine ae_of_all _ fun w q hq => ?_
    have hX : ‖X q.1 w‖ ≤ K w/e := norm_deriv_le_of_nonreal_height_floor (hF w) he
      (fun z hz => (hBound w z hz).1) hq.1
    have hY : ‖Y q.2 w‖ ≤ K w/e := norm_deriv_le_of_nonreal_height_floor (hG w) he
      (fun z hz => (hBound w z hz).2) hq.2
    have hF' := (hBound w q.1 (he2.trans hq.1.le)).1
    have hG' := (hBound w q.2 (he2.trans hq.2.le)).2
    unfold D
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    have h₁ : ‖F q.1 w‖*(‖Y q.2 w‖*‖snd ℂ ℂ ℂ‖) ≤ K w*(K w/e) := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ)).trans
        (mul_le_mul hF' hY (norm_nonneg _) (hK₀ w))
    have h₂ : ‖G q.2 w‖*(‖X q.1 w‖*‖fst ℂ ℂ ℂ‖) ≤ K w*(K w/e) := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ)).trans
        (mul_le_mul hG' hX (norm_nonneg _) (hK₀ w))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hDiff : ∀ᵐ w ∂μ, ∀ q ∈ S, HasFDerivAt (fun v => H v w) (D q w) q := by
    refine ae_of_all _ fun w q hq => ?_
    have h₁ := (hF w q.1 (hNZ hq.1)).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
    have h₂ := (hG w q.2 (hNZ hq.2)).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
    exact h₁.mul h₂
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hS hMeas hHI hDm hLocal
    (hK₂.const_mul _) hDiff).differentiableAt.differentiableWithinAt

end LevyProbe
