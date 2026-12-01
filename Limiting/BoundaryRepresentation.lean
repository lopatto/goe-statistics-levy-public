module

public import Limiting.FixedPointBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Stable inverse-moment identities at real spectral parameters. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

private def verticalLine (E η : ℝ) : ℂ := (E : ℂ) + Complex.I * (η : ℂ)

private theorem continuous_verticalLine (E : ℝ) : Continuous (verticalLine E) :=
  continuous_const.add (continuous_const.mul Complex.continuous_ofReal)

private theorem verticalLine_zero (E : ℝ) : verticalLine E 0 = (E : ℂ) := by
  simp [verticalLine]

private theorem verticalLine_im (E η : ℝ) : (verticalLine E η).im = η := by
  simp [verticalLine]

private theorem stableDenominator_verticalLine (p E : ℝ) (w : ℂ) (l η : ℝ) :
    stableDenominator p (verticalLine E η) w l = (η : ℂ) + stableDenominator p (E : ℂ) w l := by
  have hi : -Complex.I * (Complex.I * (η : ℂ)) = (η : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  unfold stableDenominator verticalLine
  rw [mul_add, hi]
  abel

private theorem norm_stableDenominator_real_le_verticalLine {p E η l : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) {w : ℂ} (hw : sector p w) (hη : 0 ≤ η) (hl : 0 ≤ l) :
    ‖stableDenominator p (E : ℂ) w l‖ ≤ ‖stableDenominator p (verticalLine E η) w l‖ := by
  let D := stableDenominator p (E : ℂ) w l
  have hD : 0 ≤ D.re := by
    simpa only [Complex.ofReal_im] using im_le_stableDenominator_re hp hp₁ (z := (E : ℂ)) hw hl
  rw [stableDenominator_verticalLine]
  have hsq : ‖D‖ ^ 2 ≤ ‖(η : ℂ) + D‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, zero_add]
    nlinarith [mul_nonneg hη hD, sq_nonneg η]
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq

/-- A nonzero point of the closed sector has strictly positive real part. -/
theorem sector_re_pos_of_ne_zero {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {w : ℂ} (hw : sector p w) (hw₀ : w ≠ 0) : 0 < w.re := by
  obtain ⟨hRe, hIm⟩ := (sector_iff_abs_im_le hp hp₁ w).mp hw
  by_contra! hre
  have hz : w.re = 0 := le_antisymm hre hRe
  rw [hz, mul_zero] at hIm
  exact hw₀ (Complex.ext (by simpa using hz) (by simpa using hIm))

private theorem ae_stableDenominator_real_mem_slitPlane {p E : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) {w : ℂ} (hw : sector p w) (hw₀ : w ≠ 0) :
    ∀ᵐ l ∂positiveStableMeasure p, stableDenominator p (E : ℂ) w l ∈ Complex.slitPlane := by
  let u := w ^ ((p⁻¹ : ℝ) : ℂ)
  let a := -Complex.I * (E : ℂ)
  have hu : u ≠ 0 := by intro h; exact hw₀ ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hne : ∀ᵐ l ∂positiveStableMeasure p, l ≠ (-(a / u).re) :=
    ae_iff.mpr (by simpa using positiveStableMeasure_singleton hp hp₁ (-(a / u).re))
  filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁, hne] with l hl hln
  have hDen : stableDenominator p (E : ℂ) w l = u * ((l : ℂ) + a / u) := by
    change a + (l : ℂ) * u = _
    rw [mul_add, mul_comm u (l : ℂ), mul_div_cancel₀ _ hu]
    ring
  have hDenNe : stableDenominator p (E : ℂ) w l ≠ 0 := by
    rw [hDen]
    refine mul_ne_zero hu ?_
    intro h
    have hre := congrArg Complex.re h
    change l + (a / u).re = 0 at hre
    exact hln (eq_neg_of_add_eq_zero_left hre)
  have hD : 0 ≤ (stableDenominator p (E : ℂ) w l).re := by
    simpa only [Complex.ofReal_im] using im_le_stableDenominator_re hp hp₁.le (z := (E : ℂ)) hw hl
  apply Complex.mem_slitPlane_iff.mpr
  rcases hD.eq_or_lt with h | h
  · exact Or.inr (fun hs => hDenNe (Complex.ext (by simpa using h.symm) (by simpa using hs)))
  · exact Or.inl h

private theorem laplaceMoment_eq_integral_stableDenominator_real {p κ E : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hκ : 0 < κ) {w : ℂ} (hw : sector p w) (hw₀ : w ≠ 0)
    (hI : Integrable (fun l => stableDenominator p (E : ℂ) w l ^ ((-κ : ℝ) : ℂ))
      (positiveStableMeasure p)) :
    laplaceMoment p (κ - 1) (E : ℂ) w = (Real.Gamma κ : ℂ) *
      ∫ l, stableDenominator p (E : ℂ) w l ^ ((-κ : ℝ) : ℂ) ∂positiveStableMeasure p := by
  let μ := positiveStableMeasure p
  let L := 𝓝[Ioi (0 : ℝ)] 0
  let f (η l : ℝ) := stableDenominator p (verticalLine E η) w l ^ ((-κ : ℝ) : ℂ)
  have hZ : Tendsto (verticalLine E) L (𝓝 (E : ℂ)) := by
    rw [← verticalLine_zero E]
    exact (continuous_verticalLine E).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hAE := ae_stableDenominator_real_mem_slitPlane (E := E) hp hp₁ hw hw₀
  have hDCT : Tendsto (fun η => ∫ l, f η l ∂μ) L
      (𝓝 (∫ l, stableDenominator p (E : ℂ) w l ^ ((-κ : ℝ) : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun l => ‖stableDenominator p (E : ℂ) w l ^ ((-κ : ℝ) : ℂ)‖) ?_ ?_ hI.norm ?_
    · refine Eventually.of_forall fun η => Measurable.aestronglyMeasurable ?_
      unfold f stableDenominator
      fun_prop
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with η hη
      filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁, hAE] with l hl hslit
      unfold f
      rw [Complex.norm_cpow_real, Complex.norm_cpow_real]
      exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hslit))
        (norm_stableDenominator_real_le_verticalLine hp hp₁.le hw hη.le hl) (neg_nonpos.mpr hκ.le)
    · filter_upwards [hAE] with l hl
      have hDen : Continuous fun z : ℂ => stableDenominator p z w l := by
        unfold stableDenominator
        fun_prop
      exact (continuousAt_cpow_const hl).tendsto.comp ((hDen.tendsto _).comp hZ)
  let b := w.re
  have hb : 0 < b := sector_re_pos_of_ne_zero hp hp₁ hw hw₀
  let S : Set (ℂ × ℂ) := {v | 0 ≤ v.1.im ∧ b ≤ v.2.re}
  have hpair : Tendsto (fun η => (verticalLine E η, w)) L (𝓝[S] ((E : ℂ), w)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact hZ.prodMk_nhds tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with η hη
      exact ⟨by simpa [verticalLine_im] using hη.le, le_rfl⟩
  have hCont : ContinuousWithinAt (fun v : ℂ × ℂ => laplaceMoment p (κ - 1) v.1 v.2)
      S ((E : ℂ), w) :=
    continuousOn_laplaceMoment hp hp₁ (by linarith) le_rfl hb.le (.inr hb) _ ⟨by simp, le_rfl⟩
  have hContinuous : Tendsto (fun η => laplaceMoment p (κ - 1) (verticalLine E η) w) L
      (𝓝 (laplaceMoment p (κ - 1) (E : ℂ) w)) := hCont.tendsto.comp hpair
  have hLimit := hDCT.const_mul (Real.Gamma κ : ℂ)
  have hEq : (fun η => (Real.Gamma κ : ℂ) * ∫ l, f η l ∂μ) =ᶠ[L]
      (fun η => laplaceMoment p (κ - 1) (verticalLine E η) w) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with η hη
    exact (laplaceMoment_eq_integral_stableDenominator hp hp₁ hκ
      (by rwa [verticalLine_im]) hw).2.symm
  exact tendsto_nhds_unique hContinuous (hLimit.congr' hEq)

/-- `SmallE`: the fractional moment formula extends to a real spectral parameter whenever
its second argument is a nonzero point of the closed sector. -/
theorem phi_eq_integral_stableDenominator_real {α E : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {w : ℂ} (hw : sector (α / 2) w) (hw₀ : w ≠ 0) :
    phi α (E : ℂ) w =
      ∫ l, stableDenominator (α / 2) (E : ℂ) w l ^ ((-(α / 2) : ℝ) : ℂ)
        ∂positiveStableMeasure (α / 2) := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  rw [phi_eq_laplaceMoment, laplaceMoment_eq_integral_stableDenominator_real hp hp₁ hp hw hw₀
    (integrable_stableDenominator_inversePower hp hp₁ hw₀), mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne'

theorem re_stableDenominator_at_real (p E l : ℝ) (w : ℂ) :
    (stableDenominator p (E : ℂ) w l).re = l * (w ^ ((p⁻¹ : ℝ) : ℂ)).re := by
  simp [stableDenominator, neg_mul]

private theorem integrable_stableDenominator_inv_of_real {p E : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hE : E ≠ 0) {w : ℂ} (hw : sectorInterior p w) :
    Integrable (fun l => (stableDenominator p (E : ℂ) w l)⁻¹) (positiveStableMeasure p) := by
  let μ := positiveStableMeasure p
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let u := w ^ ((p⁻¹ : ℝ) : ℂ)
  let a := -Complex.I * (E : ℂ)
  let D (l : ℝ) := stableDenominator p (E : ℂ) w l
  have hu : 0 < u.re := re_cpow_inv_pos hp hw
  have hunorm : 0 < ‖u‖ := hu.trans_le (Complex.re_le_norm u)
  have ha : ‖a‖ = |E| := by
    simp only [a, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  let d := |E| / (2 * ‖u‖)
  have hd : 0 < d := div_pos (abs_pos.mpr hE) (by positivity)
  let C := min (|E| / 2) (d * u.re)
  have hC : 0 < C := lt_min (half_pos (abs_pos.mpr hE)) (mul_pos hd hu)
  have hmeas : Measurable (fun l => (D l)⁻¹) := by
    unfold D stableDenominator
    fun_prop
  refine (integrable_const C⁻¹).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
  suffices hD : C ≤ ‖D l‖ by
    rw [norm_inv]
    exact inv_anti₀ hC hD
  by_cases hld : l ≤ d
  · have hmul : l * ‖u‖ ≤ |E| / 2 := by
      have h := (le_div_iff₀ (show 0 < 2 * ‖u‖ by positivity)).mp hld
      linarith
    have hSub : a = D l - (l : ℂ) * u := by
      change a = a + (l : ℂ) * u - (l : ℂ) * u
      ring
    have h := norm_sub_le (D l) ((l : ℂ) * u)
    rw [← hSub, ha, norm_mul, Complex.norm_of_nonneg hl] at h
    exact (min_le_left _ _).trans (by linarith)
  · have h : d * u.re ≤ (D l).re := by
      change d * u.re ≤ (stableDenominator p (E : ℂ) w l).re
      rw [re_stableDenominator_at_real]
      exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hld)) hu.le
    exact (min_le_right _ _).trans (h.trans (Complex.re_le_norm _))

/-- `bulkpositive`: the first inverse moment is strictly positive at a nonzero real
spectral parameter and an interior sector point. -/
theorem re_psi_pos_of_real {α E : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (hE : E ≠ 0) {w : ℂ} (hw : sectorInterior (α / 2) w) :
    0 < (psi α (E : ℂ) w).re := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let μ := positiveStableMeasure (α / 2)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let f (l : ℝ) := (stableDenominator (α / 2) (E : ℂ) w l)⁻¹
  have hI : Integrable f μ := integrable_stableDenominator_inv_of_real hp hp₁ hE hw
  have hw₀ : w ≠ 0 := by intro h; simpa [h] using hw.1
  have h := laplaceMoment_eq_integral_stableDenominator_real (E := E) hp hp₁ zero_lt_one
    (sectorInterior_sector hp.le hp₁.le hw) hw₀
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, Complex.cpow_neg_one] using hI)
  rw [psi_eq_laplaceMoment]
  have hEq : laplaceMoment (α / 2) 0 (E : ℂ) w = ∫ l, f l ∂μ := by
    simpa only [sub_self, Real.Gamma_one, Complex.ofReal_neg, Complex.ofReal_one, one_mul, Complex.cpow_neg_one]
      using h
  have hre : (∫ l, (f l).re ∂μ) = (∫ l, f l ∂μ).re := integral_re hI
  rw [hEq, ← hre]
  apply integral_pos_of_ae_pos hI.re
  filter_upwards [ae_pos_positiveStableMeasure hp hp₁] with l hl
  have hDen : 0 < (stableDenominator (α / 2) (E : ℂ) w l).re := by
    rw [re_stableDenominator_at_real]
    exact mul_pos hl (re_cpow_inv_pos hp hw)
  change 0 < ((stableDenominator (α / 2) (E : ℂ) w l)⁻¹).re
  rw [Complex.inv_re]
  exact div_pos hDen (Complex.normSq_pos.mpr (by intro heq; simp [heq] at hDen))

end LevyProbe
