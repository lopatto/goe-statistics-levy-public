module

public import Gaussian.DeformedShiftGrowingPrimitive
public import Gaussian.GOEShiftHeatProfileVariance

/-! The actual physical heat primitive can be compactified at a growing
spectral radius while preserving all native contour norms. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace LevyProbe

/-- The actual raw shift primitive with its distant spectral cutoff. -/
def deformedShiftGrowingRawHeatProfileTest (time density cutoff : ℝ≥0) (r R : ℝ) : ℝ → ℝ :=
  scaledShiftCutoff R * goeShiftRawHeatProfileTest time density cutoff r

theorem deformedShiftGrowingRawHeatProfileTest_eq_raw
    (time density cutoff : ℝ≥0) (r : ℝ) {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    deformedShiftGrowingRawHeatProfileTest time density cutoff r R x =
      goeShiftRawHeatProfileTest time density cutoff r x := by
  simp only [deformedShiftGrowingRawHeatProfileTest,Pi.mul_apply,scaledShiftCutoff_eq_one hR hx,one_mul]

/-- The physical profile uses the ordinary physical cutoff. Equivalently,
the label cutoff has radius equal to the physical radius times density. -/
theorem deformedShiftGrowingRawHeatProfileTest_eq_label
    {time density cutoff : ℝ≥0} (hρ : 0 < density) (r R : ℝ) :
    deformedShiftGrowingRawHeatProfileTest time density cutoff r R = fun x =>
      compactCutoffShiftPrimitive (scaledShiftCutoff ((density : ℝ)*R)) (scaledShiftCutoff r)
        (truncatedCauchyLabelDensity time density cutoff) ((density : ℝ)*x) := by
  funext x
  have hρ' : 0 < (density : ℝ) := hρ
  have hCut : scaledShiftCutoff ((density : ℝ)*R) ((density : ℝ)*x) = scaledShiftCutoff R x := by
    unfold scaledShiftCutoff
    rw [mul_div_mul_left _ _ hρ'.ne']
  simp only [deformedShiftGrowingRawHeatProfileTest,goeShiftRawHeatProfileTest,
    compactCutoffShiftPrimitive,Pi.mul_apply,hCut,
    cutoffShiftPrimitive_truncatedCauchyLabelDensity_eq_physical hρ]

/-- The exact support and far derivative conditions of the native
primitive, together with the required physical L¹ norms. -/
theorem exists_deformedShiftGrowingRawHeatProfileTest_norms {density : ℝ≥0} (hρ : 0 < density) :
    ∃ B > 0, ∀ (time cutoff : ℝ≥0) (r R : ℝ), 0 < time → time ≤ 1 → time ≤ cutoff →
      (time : ℝ) ≤ r → 0 < R → 1 ≤ (density : ℝ)*R →
      let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Icc (-(2*R)) (2*R) ∧
        (∀ x, |f x| ≤ 1) ∧
        (∫ x, |f x|) ≤ B*R ∧ (∫ x, |deriv f x|) ≤ B ∧
        (∫ x, |deriv (deriv f) x|) ≤ B/(time : ℝ) ∧
        (∀ x, |x| < R → 2*r < (density : ℝ)*|x| → deriv f x = 0) ∧
        (∀ x, 2*R < |x| → deriv f x = 0) ∧
        ∀ S : Set ℝ, MeasurableSet S → (∀ x ∈ S, 2*r < (density : ℝ)*|x|) →
          (∫ x in S, |deriv (deriv f) x|) ≤ B/R := by
  let ρ : ℝ := density
  have hρ' : 0 < ρ := hρ
  obtain ⟨B₀,hB₀,hLabel⟩ := exists_compactCutoffShiftPrimitive_growing_label_norm_bounds hρ
  let L := ∫ x, |deriv (deriv unitShiftBump) x|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  let B := B₀+ρ*B₀+L
  refine ⟨B,by unfold B; positivity,?_⟩
  intro time cutoff r R ht ht₁ htc hr hR hRR f
  let θ := scaledShiftCutoff R
  let χ (x : ℝ) := scaledShiftCutoff r (ρ*x)
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let g := compactCutoffShiftPrimitive (scaledShiftCutoff (ρ*R)) (scaledShiftCutoff r)
    (truncatedCauchyLabelDensity time density cutoff)
  have hr' : 0 < r := (show 0 < (time : ℝ) from ht).trans_le hr
  have htc' := ht.trans_le htc
  have hθ : ContDiff ℝ ∞ θ := contDiff_scaledShiftCutoff R
  have hχ : ContDiff ℝ ∞ χ := (contDiff_scaledShiftCutoff r).comp (contDiff_const.mul contDiff_id)
  have hps : ContDiff ℝ ∞ p := contDiff_truncatedCauchyLebesgueDensity ht hρ htc'
  obtain ⟨hp,hMass⟩ := truncatedCauchyLebesgueDensity_mass ht hρ htc'
  have hp₀ := (truncatedCauchyLebesgueDensity_spec ht hρ htc').1
  have hχRange (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := scaledShiftCutoff_mem_Icc r (ρ*x)
  have hf : ContDiff ℝ ∞ f := contDiff_compactCutoffShiftPrimitive hθ hχ hps
  have hfS : HasCompactSupport f :=
    hasCompactSupport_compactCutoffShiftPrimitive (hasCompactSupport_scaledShiftCutoff hR) χ p
  have hfSupp : tsupport f ⊆ Icc (-(2*R)) (2*R) :=
    (tsupport_compactCutoffShiftPrimitive_subset θ χ p).trans (tsupport_scaledShiftCutoff_subset hR)
  have hfB (x : ℝ) : |f x| ≤ 1 := by
    have hG := (abs_cutoffShiftPrimitive_le_integral_profile hχ.continuous.measurable
      hχRange hp hp₀ x).trans_eq hMass
    change |θ x*cutoffShiftPrimitive χ p x| ≤ 1
    rw [abs_mul,abs_of_nonneg (scaledShiftCutoff_mem_Icc R x).1]
    exact (mul_le_mul (scaledShiftCutoff_mem_Icc R x).2 hG (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hB₀B : B₀ ≤ B := by unfold B; linarith only [hL,mul_nonneg hρ'.le hB₀.le]
  have hρB : ρ*B₀ ≤ B := by unfold B; linarith only [hL,hB₀]
  have hLB : L ≤ B := by unfold B; linarith only [hB₀,mul_nonneg hρ'.le hB₀.le]
  obtain ⟨hg₀,hg₁,hg₂,_⟩ := hLabel time cutoff r (ρ*R) ht ht₁ htc hr hRR
  have hfg : f = fun x => g (ρ*x) := deformedShiftGrowingRawHeatProfileTest_eq_label hρ r R
  obtain ⟨hsc₀,hsc₁,hsc₂⟩ := integral_abs_derivs_comp_mul_left_real hρ' g
  have hχZero {x : ℝ} (hx : 2*r < ρ*|x|) : χ =ᶠ[𝓝 x] fun _ => 0 := by
    have h₀ := eventuallyEq_zero_scaledShiftCutoff hr'
      (show 2*r < |ρ*x| by rw [abs_mul,abs_of_pos hρ']; exact hx)
    exact h₀.comp_tendsto ((continuous_const.mul continuous_id).continuousAt)
  refine ⟨hf,hfS,hfSupp,hfB,?_,?_,?_,?_,?_,?_⟩
  · rw [hfg,hsc₀]
    refine ((mul_le_mul_of_nonneg_left hg₀ (by positivity)).trans_eq (by
      field_simp [hρ'.ne'])).trans (mul_le_mul_of_nonneg_right hB₀B hR.le)
  · rw [hfg,hsc₁]
    exact hg₁.trans hB₀B
  · rw [hfg,hsc₂]
    exact (mul_le_mul_of_nonneg_left hg₂ hρ'.le).trans_eq (by ring)
      |>.trans (div_le_div_of_nonneg_right hρB (by positivity))
  · intro x hx hInner
    exact (derivs_compactCutoffShiftPrimitive_eq_zero hθ hχ hps
      (eventuallyEq_one_scaledShiftCutoff hR hx) (hχZero hInner)).1
  · intro x hx
    have hZero : θ =ᶠ[𝓝 x] fun _ => 0 := eventuallyEq_zero_scaledShiftCutoff hR hx
    have hfZero : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hZero] with y hy
      change θ y*cutoffShiftPrimitive χ p y = 0
      rw [hy,zero_mul]
    exact hfZero.deriv_eq.trans (deriv_const x 0)
  · intro S hS hFar
    refine (integral_abs_compactCutoffShiftPrimitive_secondDerivative_far_le
      hχ hps hχRange hp hp₀ hMass hR hS ?_).trans ?_
    · intro x hx
      have h := hχZero (hFar x hx)
      exact ⟨h.eq_of_nhds,h.deriv_eq.trans (deriv_const x 0)⟩
    · rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hLB hR.le

end LevyProbe
