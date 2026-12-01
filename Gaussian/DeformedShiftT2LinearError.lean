module

public import Gaussian.DeformedShiftT2CenteredDiagonal
public import Gaussian.DeformedShiftT2PhaseRemainder
public import Gaussian.DeformedShiftT2ReciprocalActual
public import Gaussian.DeformedShiftT2PhaseHelfferInsert
import Gaussian.GOEConditioning

/-! The exact linear T2 term and its measured phase and reciprocal errors. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The source T2 site contribution becomes the actual centered
denominator's two-height covariance, with the same measured event
controlling the phase Taylor and reciprocal remainders. -/
theorem norm_integral_phaseDifference_sub_helffer_centeredSchur_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {e : ℝ} (he : 0 < e) (hχ₁ : ∀ y ∈ Ioo (-e) e, χ y = 1) (heven : ∀ y, χ (-y) = χ y)
    {S : Set (UpperEntries n)} (hS : MeasurableSet S) {d L : ℝ} (hd : 0 ≤ d) (hL : 0 < L)
    (hFloor : ∀ w ∈ S, L ≤ ‖deformedShiftSchurDenominator w i z.re z.im‖) :
    let μ := gaussianFrom u t
    let a := z.im
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let a₀ := ∫ v, A v ∂μ
    let D (w : UpperEntries n) := A w-a₀
    let G (w : UpperEntries n) := diagonalResolvent w i z.re z.im-
      (∫ v, diagonalResolvent v i z.re z.im ∂μ)
    let P := deformedShiftMinorPhase μ f i s
    let W := shiftSpectralPhase μ f s
    let Δ := deformedShiftDeletionStatistic μ f i
    let U (w : UpperEntries n) := P w*D w
    let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*
      deformedShiftComplexDeletionCovariance μ i U ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
    let J := ∫ w, (Δ w)^2 ∂μ
    let p := μ.real Sᶜ
    a ≤ ‖a₀‖ → d ≤ ‖a₀‖/2 → (∀ w ∈ S, ‖D w‖ ≤ d) →
    ‖(∫ w, G w*(W w-P w) ∂μ)-
      ((s : ℂ)*Complex.I/a₀^2)*(Complex.ofReal (2*Real.pi))⁻¹*(∫ v, F v)‖ ≤
      s^2*((4*d/‖a₀‖^2+(2/a)*p)*J+(2/a)*(4*(n : ℝ)*B)^2*p)+
        |s| *(2*Real.sqrt J*Real.sqrt (((∫ w, ‖D w‖^4 ∂μ)/L^2+
          Real.sqrt (∫ w, ‖D w‖^8 ∂μ)*Real.sqrt p/a^2)/‖a₀‖^4)) := by
  intro μ a A a₀ D G P W Δ U F J p ha₀ hd₀ hGood
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let Z (w : UpperEntries n) := diagonalResolvent w i z.re z.im
  let Y (w : UpperEntries n) := (Δ w : ℂ)*P w
  have hη : 0 < a := hz
  have h₀ : a₀ ≠ 0 := norm_pos_iff.mp (hη.trans_le ha₀)
  have hzAbs : |z.im| = a := abs_of_pos hz
  have hPC (w : UpperEntries n) : ‖P w‖ ≤ 1 := (norm_deformedShiftMinorPhase μ f i s w).le
  have hP := measurable_deformedShiftMinorPhase μ hf.continuous.measurable i s
  have hΔ := measurable_deformedShiftDeletionStatistic μ hf.continuous.measurable i
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let T (w : UpperEntries n) := zeroSites w {i}
  let _ : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable).2 inferInstance
  have hΔcap (w : UpperEntries n) : |Δ w| ≤ 4*(n : ℝ)*B :=
    (abs_sub _ _).trans ((add_le_add
      (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ) hB w)
      (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ.map T) hB (T w))).trans_eq (by ring))
  have hΔ₂ : MemLp Δ 2 μ := (memLp_const (4*(n : ℝ)*B)).of_le hΔ.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]; exact hΔcap w)
  have hD₂ : MemLp D 2 μ := (memLp_deformedShiftSchurDenominator_nat_of_ne
    u hu i ht hz.ne' (by decide : 0 < (2:ℕ))).sub (memLp_const _)
  have hZ : Integrable Z μ := (integrable_const a⁻¹).mono'
    (continuous_resolventEntry i i z.re z.im hz.ne').measurable.aestronglyMeasurable
    (ae_of_all _ fun w => norm_resolventEntry_le_inv_height w i i z.re hz)
  have hG : Integrable G μ := hZ.sub (integrable_const _)
  have hYm : Measurable Y := (Complex.continuous_ofReal.measurable.comp hΔ).mul hP
  have hY (w : UpperEntries n) : ‖Y w‖ ≤ 4*(n : ℝ)*B := by
    unfold Y
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hPC w)).trans (hΔcap w)
  have hIg : Integrable (fun w => G w*Y w) μ :=
    hG.mul_bdd hYm.aestronglyMeasurable (ae_of_all _ hY)
  have hId : Integrable (fun w => (D w/a₀^2)*Y w) μ :=
    ((hD₂.integrable (by norm_num)).div_const _).mul_bdd hYm.aestronglyMeasurable (ae_of_all _ hY)
  have hL₁ (w : UpperEntries n) (hw : w ∈ S) : ‖G w‖ ≤ 4*d/‖a₀‖^2+(2/a)*p := by
    have h := norm_centered_diagonalResolvent_le_of_schur_event u i t hz.ne' hd hS
      (by simpa only [hzAbs] using ha₀) hd₀ hGood w hw
    simpa only [hzAbs] using h
  have hTaylor := norm_integral_centeredDiagonal_phase_sub_linear_le_of_good
    (μ := μ) hf.continuous.measurable hB i s z.re hz hS (by positivity) hL₁
  have hRec := norm_integral_weighted_centeredDiagonal_sub_linear_le u hu i ht hz.ne'
    hP hPC hΔ₂ hL hS hFloor h₀
  rw [hzAbs] at hRec
  have hEq₁ : (∫ w, P w*(Δ w : ℂ)*(G w-D w/a₀^2) ∂μ) =
      (∫ w, G w*(Δ w : ℂ)*P w ∂μ)-(a₀^2)⁻¹*(∫ w, U w*(Δ w : ℂ) ∂μ) := by
    calc
      _ = ∫ w, G w*Y w-(D w/a₀^2)*Y w ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun w => by unfold Y; ring
      _ = _ := by
        rw [integral_sub hIg hId,← integral_const_mul]
        congr 1
        · apply integral_congr_ae
          exact ae_of_all _ fun w => by unfold Y; ring
        · apply integral_congr_ae
          exact ae_of_all _ fun w => by unfold U Y; ring
  change ‖∫ w, P w*(Δ w : ℂ)*(G w-D w/a₀^2) ∂μ‖ ≤ _ at hRec
  rw [hEq₁] at hRec
  have hHS := (integral_minorPhase_mul_centeredSchur_mul_deletionStatistic_eq_helffer u hu i ht hz.ne'
    s hf hχ hfS hχS he hχ₁ heven).2
  change (∫ w, U w*(Δ w : ℂ) ∂μ) = (Complex.ofReal (2*Real.pi))⁻¹*(∫ v, F v) at hHS
  rw [show ((s : ℂ)*Complex.I/a₀^2)*(Complex.ofReal (2*Real.pi))⁻¹*(∫ v, F v) =
    ((s : ℂ)*Complex.I)*((a₀^2)⁻¹*(∫ w, U w*(Δ w:ℂ) ∂μ)) by rw [hHS]; ring]
  let C := (s : ℂ)*Complex.I
  let I := ∫ w, G w*(W w-P w) ∂μ
  let K := ∫ w, G w*(Δ w : ℂ)*P w ∂μ
  let R := (a₀^2)⁻¹*(∫ w, U w*(Δ w : ℂ) ∂μ)
  change ‖I-C*R‖ ≤ _
  rw [show I-C*R = (I-C*K)+C*(K-R) by ring]
  refine (norm_add_le _ _).trans (add_le_add hTaylor ?_)
  rw [norm_mul,show ‖C‖ = |s| by unfold C; rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]]
  exact mul_le_mul_of_nonneg_left hRec (abs_nonneg _)

end LevyProbe
