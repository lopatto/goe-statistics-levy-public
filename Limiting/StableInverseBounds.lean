module

public import Limiting.LaplaceRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Stable.PDF

/-! Uniform fractional inverse-moment bounds for the scalar positive stable law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace LevyProbe

open TauCeti.Probability

attribute [local fun_prop] measurable_rpow_const

/-- The positive stable law is absolutely continuous and bounded by a constant multiple of
Lebesgue measure. -/
theorem positiveStableMeasure_le_smul_volume {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ∃ M : ℝ, 0 < M ∧ positiveStableMeasure p ≤ ENNReal.ofReal M • volume := by
  let s := positiveStableScale p
  let m := (s : ℝ) * Real.tan (Real.pi * p / 2)
  let M := Real.Gamma p⁻¹ / (Real.pi * p * s)
  have hs : 0 < s := positiveStableScale_pos hp hp₁
  have hM : 0 < M := div_pos (Real.Gamma_pos_of_pos (inv_pos.mpr hp))
    (mul_pos (mul_pos Real.pi_pos hp) (NNReal.coe_pos.mpr hs))
  refine ⟨M, hM, ?_⟩
  change stableMeasure p 1 s m ≤ _
  rw [stableMeasure_eq_withDensity_ofReal p 1 hs, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal
    (stablePDFReal_le hp.le 1 s m x))

/-- All strictly positive intervals have positive mass under the positive stable law. -/
theorem positiveStableMeasure_Ioo_pos {p a b : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (ha : 0 ≤ a) (hab : a < b) : 0 < positiveStableMeasure p (Ioo a b) := by
  let x := (a + b) / 2
  have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hs : x ∈ (positiveStableMeasure p).support := by
    rw [support_positiveStableMeasure hp hp₁]
    exact ha.trans hx.1.le
  exact (Measure.mem_support_iff_forall x).mp hs (Ioo a b) (isOpen_Ioo.mem_nhds hx)

theorem positiveStableMeasure_singleton {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (x : ℝ) :
    positiveStableMeasure p {x} = 0 := by
  obtain ⟨M, _, hM⟩ := positiveStableMeasure_le_smul_volume hp hp₁
  exact le_antisymm ((hM {x}).trans_eq (by simp)) zero_le

theorem ae_pos_positiveStableMeasure {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ∀ᵐ l ∂positiveStableMeasure p, 0 < l := by
  have hne : ∀ᵐ l ∂positiveStableMeasure p, l ≠ 0 :=
    ae_iff.mpr (by simpa using positiveStableMeasure_singleton hp hp₁ 0)
  filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁, hne] with l hl hlne
  exact lt_of_le_of_ne hl hlne.symm

private theorem inversePower_intervalIntegrable {p : ℝ} (hp₁ : p < 1) :
    IntervalIntegrable (fun l : ℝ => |l| ^ (-p)) volume (-1) 1 := by
  have h : IntegrableOn (fun l : ℝ => |l| ^ (-p)) (ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := p) (by simp) (by simpa using hp₁) ?_ ?_
    · exact ae_of_all _ fun l => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_eq_abs, one_mul]
    · exact ((measurable_rpow_const (-p)).comp continuous_abs.measurable).aestronglyMeasurable
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr h

/-- Bounded density and `p < 1` control the singularity at every translated location.
The same constant works for all locations. -/
theorem uniform_integral_inversePower_shift_positiveStableMeasure {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ,
      Integrable (fun l : ℝ => |l + a| ^ (-p)) (positiveStableMeasure p) ∧
        (∫ l : ℝ, |l + a| ^ (-p) ∂positiveStableMeasure p) ≤ C := by
  let μ := positiveStableMeasure p
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  obtain ⟨M, hM₀, hM⟩ := positiveStableMeasure_le_smul_volume hp hp₁
  let J := ∫ l in Ioc (-1 : ℝ) 1, |l| ^ (-p)
  have hJ : 0 ≤ J := integral_nonneg (fun l => Real.rpow_nonneg (abs_nonneg l) _)
  refine ⟨M * J + 1, by linarith [mul_nonneg hM₀.le hJ], ?_⟩
  intro a
  let f (l : ℝ) := |l + a| ^ (-p)
  let I := Ioc (-1 - a) (1 - a)
  have haI : -1 - a ≤ 1 - a := by linarith
  have hI : MeasurableSet I := measurableSet_Ioc
  have hf : Measurable f := by unfold f; fun_prop
  have hfi : IntegrableOn f I volume := by
    have h := (inversePower_intervalIntegrable hp₁).comp_add_right a
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le haI).mp
    convert h using 1
  have hIntVol : (∫ l in I, f l) = J := by
    unfold J
    rw [← intervalIntegral.integral_of_le haI, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    unfold f
    simpa only [sub_add_cancel] using
      intervalIntegral.integral_comp_add_right (fun x : ℝ => |x| ^ (-p)) (a := -1 - a)
        (b := 1 - a) a
  have hMeasI : μ.restrict I ≤ ENNReal.ofReal M • volume.restrict I := by
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono (Subset.rfl) hM
  have hfi' : Integrable f (ENNReal.ofReal M • volume.restrict I) :=
    hfi.smul_measure ENNReal.ofReal_ne_top
  have hIntI : IntegrableOn f I μ := hfi'.mono_measure hMeasI
  have hBoundI : (∫ l in I, f l ∂μ) ≤ M * J := by
    have h := integral_mono_measure hMeasI (ae_of_all _ fun l => Real.rpow_nonneg (abs_nonneg _) _) hfi'
    rwa [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hM₀.le, hIntVol] at h
  have hBoundIc (l : ℝ) (hl : l ∈ Iᶜ) : f l ≤ 1 := by
    have hlarge : 1 ≤ |l + a| := by
      change ¬(-1 - a < l ∧ l ≤ 1 - a) at hl
      by_contra! h
      obtain ⟨h₁, h₂⟩ := abs_lt.mp h
      exact hl ⟨by linarith, by linarith⟩
    simpa [f] using Real.rpow_le_rpow_of_nonpos zero_lt_one hlarge (neg_nonpos.mpr hp.le)
  have hIntIc : IntegrableOn f Iᶜ μ := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hI.compl] with l hl
    simpa [f, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hBoundIc l hl
  have hWhole : Integrable f μ := by
    simpa only [union_compl_self, integrableOn_univ] using hIntI.union hIntIc
  refine ⟨hWhole, ?_⟩
  rw [← integral_add_compl hI hWhole]
  have hIc : (∫ l in Iᶜ, f l ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ _ in Iᶜ, (1 : ℝ) ∂μ := setIntegral_mono_on hIntIc (integrable_const _) hI.compl hBoundIc
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ => zero_le_one)
      _ = 1 := by simp
  linarith

private theorem norm_le_stableDenominator_of_shift (p : ℝ) (z w : ℂ) {l : ℝ}
    (hu : w ^ ((p⁻¹ : ℝ) : ℂ) ≠ 0) :
    ‖w ^ ((p⁻¹ : ℝ) : ℂ)‖ * |l + ((-Complex.I * z) / (w ^ ((p⁻¹ : ℝ) : ℂ))).re| ≤
      ‖stableDenominator p z w l‖ := by
  let u := w ^ ((p⁻¹ : ℝ) : ℂ)
  let a := -Complex.I * z
  have hD : stableDenominator p z w l = u * ((l : ℂ) + a / u) := by
    change a + (l : ℂ) * u = _
    rw [mul_add, mul_comm u (l : ℂ), mul_div_cancel₀]
    · ring
    · exact hu
  rw [hD, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Complex.add_re, Complex.ofReal_re] using Complex.abs_re_le_norm ((l : ℂ) + a / u)

private theorem norm_stableDenominator_inversePower_le {p : ℝ} (hp : 0 < p)
    {z w : ℂ} (hw : w ≠ 0) {l : ℝ}
    (hl : l + ((-Complex.I * z) / (w ^ ((p⁻¹ : ℝ) : ℂ))).re ≠ 0) :
    ‖stableDenominator p z w l ^ ((-p : ℝ) : ℂ)‖ ≤
      ‖w‖⁻¹ * |l + ((-Complex.I * z) / (w ^ ((p⁻¹ : ℝ) : ℂ))).re| ^ (-p) := by
  let u := w ^ ((p⁻¹ : ℝ) : ℂ)
  let a := -Complex.I * z
  have hu : u ≠ 0 := by
    intro h
    exact hw ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpw : ‖u‖ ^ (-p) = ‖w‖⁻¹ := by
    change ‖w ^ ((p⁻¹ : ℝ) : ℂ)‖ ^ (-p) = _
    rw [Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg w), mul_neg,
      inv_mul_cancel₀ hp.ne', Real.rpow_neg_one]
  rw [Complex.norm_cpow_real, ← hpw, ← Real.mul_rpow (norm_nonneg u) (abs_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hnu (abs_pos.mpr hl))
    (norm_le_stableDenominator_of_shift p z w hu) (neg_nonpos.mpr hp.le)

/-- The singularity is integrable even when the Schur denominator is on the imaginary axis. -/
theorem integrable_stableDenominator_inversePower {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {z w : ℂ} (hw : w ≠ 0) :
    Integrable (fun l => stableDenominator p z w l ^ ((-p : ℝ) : ℂ)) (positiveStableMeasure p) := by
  let a := ((-Complex.I * z) / (w ^ ((p⁻¹ : ℝ) : ℂ))).re
  obtain ⟨C, _, hC⟩ := uniform_integral_inversePower_shift_positiveStableMeasure hp hp₁
  have hMeas : Measurable (fun l => stableDenominator p z w l ^ ((-p : ℝ) : ℂ)) := by
    unfold stableDenominator
    fun_prop
  refine ((hC a).1.const_mul ‖w‖⁻¹).mono' hMeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ l ∂positiveStableMeasure p, l ≠ -a :=
    ae_iff.mpr (by simpa using positiveStableMeasure_singleton hp hp₁ (-a))
  filter_upwards [hae] with l hl
  apply norm_stableDenominator_inversePower_le hp hw
  change l + a ≠ 0
  exact fun h => hl (eq_neg_of_add_eq_zero_left h)

/-- The norm of the scalar fractional inverse moment is uniformly bounded by `C / ‖w‖`. -/
theorem norm_integral_stableDenominator_inversePower_le {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ∃ C > 0, ∀ z w : ℂ, w ≠ 0 →
      ‖∫ l, stableDenominator p z w l ^ ((-p : ℝ) : ℂ) ∂positiveStableMeasure p‖ ≤ C / ‖w‖ := by
  obtain ⟨C, hC₀, hC⟩ := uniform_integral_inversePower_shift_positiveStableMeasure hp hp₁
  refine ⟨C, hC₀, ?_⟩
  intro z w hw
  let a := ((-Complex.I * z) / (w ^ ((p⁻¹ : ℝ) : ℂ))).re
  have hae : ∀ᵐ l ∂positiveStableMeasure p, l ≠ -a :=
    ae_iff.mpr (by simpa using positiveStableMeasure_singleton hp hp₁ (-a))
  have hdom : ∀ᵐ l ∂positiveStableMeasure p,
      ‖stableDenominator p z w l ^ ((-p : ℝ) : ℂ)‖ ≤ ‖w‖⁻¹ * |l + a| ^ (-p) := by
    filter_upwards [hae] with l hl
    apply norm_stableDenominator_inversePower_le hp hw
    change l + a ≠ 0
    exact fun h => hl (eq_neg_of_add_eq_zero_left h)
  calc
    _ ≤ ∫ l, ‖stableDenominator p z w l ^ ((-p : ℝ) : ℂ)‖ ∂positiveStableMeasure p :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ l, ‖w‖⁻¹ * |l + a| ^ (-p) ∂positiveStableMeasure p :=
      integral_mono_ae (integrable_stableDenominator_inversePower hp hp₁ hw).norm
        ((hC a).1.const_mul _) hdom
    _ ≤ C / ‖w‖ := by
      rw [integral_const_mul, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hC a).2 (inv_nonneg.mpr (norm_nonneg _))

end LevyProbe
