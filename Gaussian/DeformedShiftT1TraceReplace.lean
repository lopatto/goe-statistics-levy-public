module

public import Gaussian.DeformedShiftT2PhaseRemainder
public import Gaussian.DeformedShiftCovarianceHolomorphic
public import Gaussian.ShiftCauchySchwarz
import Local.BulkSpectralVariation
import Gaussian.GOEStart

/-! Replacing the minor trace paired with the minor phase by the full
trace and full phase consumes the two actual deletion variance estimates.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- Exact square-mean version of the minor-to-full T1 replacement in (6.63). -/
theorem norm_integral_minorPhase_centeredMinorTrace_sub_full_le
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (i : Fin n) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let M (w : UpperEntries n) := traceResolvent w z.re z.im
    let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
    let D := deformedShiftDeletionTrace i z
    let Δ := deformedShiftDeletionStatistic μ f i
    let W := shiftSpectralPhase μ f s
    let P := deformedShiftMinorPhase μ f i s
    ‖(∫ w, P w*(m w-(∫ v, m v ∂μ)) ∂μ)-(∫ w, W w*(M w-(∫ v, M v ∂μ)) ∂μ)‖ ≤
      Real.sqrt (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ)/(n : ℝ)+
        |s| *Real.sqrt (∫ w, (Δ w)^2 ∂μ)*Real.sqrt (∫ w, ‖M w-(∫ v, M v ∂μ)‖^2 ∂μ) := by
  intro M m D Δ W P
  let C (w : UpperEntries n) := M w-(∫ v, M v ∂μ)
  let c (w : UpperEntries n) := m w-(∫ v, m v ∂μ)
  let J (w : UpperEntries n) := D w-(∫ v, D v ∂μ)
  let η := z.im
  let _ : IsProbabilityMeasure (μ.map (zeroSites · {i})) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable).2 inferInstance
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hη : 0 < η := hz
  have hW : Measurable W := measurable_shiftSpectralPhase μ hf s
  have hP : Measurable P := measurable_deformedShiftMinorPhase μ hf i s
  have hW₁ (w : UpperEntries n) : ‖W w‖ = 1 := norm_shiftSpectralPhase μ f s w
  have hP₁ (w : UpperEntries n) : ‖P w‖ = 1 := norm_deformedShiftMinorPhase μ f i s w
  have hM : Measurable M := (continuous_traceResolvent z.re η hη.ne').measurable
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz.ne'
  have hMp (w : UpperEntries n) : ‖M w‖ ≤ η⁻¹ := norm_traceResolvent_le_inv_height hn w z.re η hz
  have hmp (w : UpperEntries n) : ‖m w‖ ≤ η⁻¹ :=
    norm_normalizedMinorResolventTrace_le_inv_height w i z.re η hz
  have hM₂ : MemLp M 2 μ := (memLp_const (η⁻¹:ℝ)).of_le hM.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hMp w)
  have hm₂ : MemLp m 2 μ := (memLp_const (η⁻¹:ℝ)).of_le hm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hmp w)
  have hC₂ : MemLp C 2 μ := hM₂.sub (memLp_const _)
  have hc₂ : MemLp c 2 μ := hm₂.sub (memLp_const _)
  have hD (w : UpperEntries n) : D w = (n : ℂ)*(M w-m w) :=
    deformedShiftDeletionTrace_eq_normalized i z w
  have hD₂ : MemLp D 2 μ := (memLp_congr_ae (ae_of_all _ hD)).2
    ((hM₂.sub hm₂).const_mul (n : ℂ))
  have hJ₂ : MemLp J 2 μ := hD₂.sub (memLp_const _)
  have hDJ (w : UpperEntries n) : c w-C w = -J w/(n : ℂ) := by
    have hDmean : (∫ v, D v ∂μ) = (n : ℂ)*((∫ v, M v ∂μ)-(∫ v, m v ∂μ)) := by
      simp_rw [hD]
      rw [integral_const_mul,integral_sub (hM₂.integrable (by norm_num)) (hm₂.integrable (by norm_num))]
    unfold c C J
    rw [hD,hDmean]
    field_simp [hNc]
    ring
  have hA : Integrable (fun w => P w*c w) μ :=
    (hc₂.integrable (by norm_num)).bdd_mul hP.aestronglyMeasurable (ae_of_all _ fun w => (hP₁ w).le)
  have hB' : Integrable (fun w => W w*C w) μ :=
    (hC₂.integrable (by norm_num)).bdd_mul hW.aestronglyMeasurable (ae_of_all _ fun w => (hW₁ w).le)
  have hBcap (w : UpperEntries n) : ‖P w-W w‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [hP₁,hW₁]; norm_num)
  have hF : Integrable (fun w => P w*(c w-C w)) μ :=
    ((hc₂.sub hC₂).integrable (by norm_num)).bdd_mul hP.aestronglyMeasurable (ae_of_all _ fun w => (hP₁ w).le)
  have hG : Integrable (fun w => (P w-W w)*C w) μ :=
    (hC₂.integrable (by norm_num)).bdd_mul (hP.sub hW).aestronglyMeasurable (ae_of_all _ hBcap)
  have hR₁ : ‖∫ w, P w*(c w-C w) ∂μ‖ ≤ Real.sqrt (∫ w, ‖J w‖^2 ∂μ)/(n : ℝ) := by
    have h := norm_integral_le_sqrt_integral_sq_mul_of_bound hJ₂
      (memLp_const (μ := μ) (p := 2) ((n : ℝ)⁻¹))
      (Z := fun w => P w*(c w-C w)) (ae_of_all _ fun w => by
        rw [norm_mul,hP₁,one_mul,hDJ,norm_div,norm_neg,Complex.norm_natCast,
          Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),div_eq_mul_inv])
    simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hN.le),integral_const,probReal_univ,one_smul,
      Real.sqrt_sq (inv_nonneg.mpr hN.le),div_eq_mul_inv] using h
  have hPdiff (w : UpperEntries n) : ‖P w-W w‖ ≤ |s| *|Δ w| := by
    rw [norm_sub_rev]
    let X := centeredShiftSpectralStatistic μ f w
    let Y := centeredShiftSpectralStatistic (μ.map (zeroSites · {i})) f (zeroSites w {i})
    change ‖Complex.exp (Complex.ofReal (s*X)*Complex.I)-
      Complex.exp (Complex.ofReal (s*Y)*Complex.I)‖ ≤ |s| *|X-Y|
    exact (norm_exp_real_mul_I_sub_le (s*X) (s*Y)).trans_eq (by rw [← mul_sub,abs_mul])
  have hΔm : Measurable Δ := measurable_deformedShiftDeletionStatistic μ hf i
  have hΔb (w : UpperEntries n) : |Δ w| ≤ 4*(n : ℝ)*B :=
    (abs_sub _ _).trans ((add_le_add (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ) hB w)
      (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ.map (zeroSites · {i})) hB
        (zeroSites w {i}))).trans_eq (by ring))
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hΔ₂ : MemLp Δ 2 μ := (memLp_const (4*(n : ℝ)*B)).of_le hΔm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]; exact hΔb w)
  have hR₂ : ‖∫ w, (P w-W w)*C w ∂μ‖ ≤
      |s| *Real.sqrt (∫ w, (Δ w)^2 ∂μ)*Real.sqrt (∫ w, ‖C w‖^2 ∂μ) := by
    have h := norm_integral_le_sqrt_integral_sq_mul_of_bound (hΔ₂.const_mul s) hC₂
      (Z := fun w => (P w-W w)*C w) (ae_of_all _ fun w => by
        rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hPdiff w) (norm_nonneg _))
    simp only [Real.norm_eq_abs,abs_mul,mul_pow,sq_abs,
      integral_const_mul,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq_eq_abs] at h
    exact h
  change ‖(∫ w, P w*c w ∂μ)-(∫ w, W w*C w ∂μ)‖ ≤ _
  rw [← integral_sub hA hB']
  have hSplit (w : UpperEntries n) : P w*c w-W w*C w =
      P w*(c w-C w)+(P w-W w)*C w := by ring
  simp_rw [hSplit]
  rw [integral_add hF hG]
  exact (norm_add_le _ _).trans (add_le_add hR₁ hR₂)

end LevyProbe
