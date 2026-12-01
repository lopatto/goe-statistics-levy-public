module

public import Gaussian.GOESpectralPhase
public import Gaussian.DeformedShiftPhaseTaylor
import Local.BulkSpectralVariation
import Local.CavityProduct

/-! The exact full/minor phase split in LSY v4 (6.44)–(6.45). -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

/-- The deleted-site phase uses the pushforward law of the zero-padded
cavity, so its centering is conditional on the correct ensemble. -/
def deformedShiftMinorPhase {n : ℕ} (μ : Measure (UpperEntries n))
    (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (w : UpperEntries n) : ℂ :=
  shiftSpectralPhase (μ.map (fun v => zeroSites v {i})) f s (zeroSites w {i})

theorem measurable_deformedShiftMinorPhase {n : ℕ} (μ : Measure (UpperEntries n))
    {f : ℝ → ℝ} (hf : Measurable f) (i : Fin n) (s : ℝ) :
    Measurable (deformedShiftMinorPhase μ f i s) :=
  (measurable_shiftSpectralPhase _ hf s).comp (measurable_zeroSites {i})

theorem norm_deformedShiftMinorPhase {n : ℕ} (μ : Measure (UpperEntries n))
    (f : ℝ → ℝ) (i : Fin n) (s : ℝ) (w : UpperEntries n) :
    ‖deformedShiftMinorPhase μ f i s w‖ = 1 :=
  norm_shiftSpectralPhase _ f s _

/-- The actual full and minor spectral phases have the exact quadratic
remainder in their centered statistic difference. -/
theorem norm_shiftSpectralPhase_sub_minor_sub_linear_le
    {n : ℕ} (μ : Measure (UpperEntries n)) (f : ℝ → ℝ)
    (i : Fin n) (s : ℝ) (w : UpperEntries n) :
    let a := centeredShiftSpectralStatistic μ f w
    let b := centeredShiftSpectralStatistic (μ.map (fun v => zeroSites v {i}))
      f (zeroSites w {i})
    ‖shiftSpectralPhase μ f s w - deformedShiftMinorPhase μ f i s w -
      Complex.ofReal (s*(a-b))*Complex.I*deformedShiftMinorPhase μ f i s w‖ ≤ s^2*(a-b)^2 := by
  intro a b
  exact norm_exp_shiftPhase_sub_base_sub_linear_le s a b

/-- The covariance splits exactly into the minor-phase term and the phase
difference term, before estimating either one. -/
theorem shiftResolventCovariance_eq_minor_phase_split
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (s E : ℝ) {η : ℝ} (hη : 0 < η) :
    let W := shiftSpectralPhase μ f s
    let D (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i E η -
      ∫ v, diagonalResolvent v i E η ∂μ
    shiftResolventCovariance μ W E η =
      (∑ i, ∫ w, D i w * deformedShiftMinorPhase μ f i s w ∂μ) +
        ∑ i, ∫ w, D i w * (W w - deformedShiftMinorPhase μ f i s w) ∂μ := by
  intro W D
  let T (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i E η
  let Z (w : UpperEntries n) := Matrix.trace (resolventMatrix w E η)
  let W₀ (i : Fin n) := deformedShiftMinorPhase μ f i s
  have hW := measurable_shiftSpectralPhase μ hf s
  have hW₀ (i : Fin n) : Measurable (W₀ i) := measurable_deformedShiftMinorPhase μ hf i s
  have hW₁ (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hW₀b (i : Fin n) (w : UpperEntries n) : ‖W₀ i w‖ ≤ 1 :=
    (norm_deformedShiftMinorPhase μ f i s w).le
  have hT (i : Fin n) : Integrable (T i) μ := by
    refine (integrable_const η⁻¹).mono'
      (continuous_resolventEntry i i E η hη.ne').measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun w => norm_resolventEntry_le_inv_height w i i E hη
  have hD (i : Fin n) : Integrable (D i) μ := (hT i).sub (integrable_const _)
  have hZ (w : UpperEntries n) : Z w = ∑ i, T i w := rfl
  have hZInt : Integrable Z μ := by
    rw [show Z = fun w => ∑ i, T i w from funext hZ]
    exact integrable_finsetSum Finset.univ (fun i _ => hT i)
  have hZMean : (∫ w, Z w ∂μ) = ∑ i, ∫ w, T i w ∂μ := by
    simp_rw [hZ, integral_finsetSum _ (fun i _ => hT i)]
  have hWI : Integrable W μ :=
    (integrable_const (1 : ℝ)).mono' hW.aestronglyMeasurable (ae_of_all _ hW₁)
  have hWD (i : Fin n) : Integrable (fun w => W w * D i w) μ :=
    (hD i).bdd_mul hW.aestronglyMeasurable (ae_of_all _ hW₁)
  have hDSum (w : UpperEntries n) : (∑ i, D i w) = Z w - ∫ v, Z v ∂μ := by
    change (∑ i, (T i w - ∫ v, T i v ∂μ)) = _
    rw [Finset.sum_sub_distrib, ← hZ w, ← hZMean]
  have hSplit : shiftResolventCovariance μ W E η = ∑ i, ∫ w, W w * D i w ∂μ := by
    calc
      _ = ∫ w, W w * (Z w - ∫ v, Z v ∂μ) ∂μ := by
        simp_rw [mul_sub]
        rw [integral_sub (hZInt.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hW₁))
          (hWI.mul_const _), integral_mul_const]
        rfl
      _ = ∫ w, ∑ i, W w * D i w ∂μ := by
        apply integral_congr_ae
        filter_upwards with w
        rw [← Finset.mul_sum, hDSum]
      _ = _ := integral_finsetSum _ (fun i _ => hWD i)
  rw [hSplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hFirst : Integrable (fun w => D i w * W₀ i w) μ :=
    (hD i).mul_bdd (hW₀ i).aestronglyMeasurable (ae_of_all _ (hW₀b i))
  have hSecond : Integrable (fun w => D i w * (W w-W₀ i w)) μ :=
    (hD i).mul_bdd (hW.sub (hW₀ i)).aestronglyMeasurable
      (ae_of_all _ fun w => (norm_sub_le _ _).trans (by linarith only [hW₁ w, hW₀b i w] :
        ‖W w‖ + ‖W₀ i w‖ ≤ 2))
  change (∫ w, W w * D i w ∂μ) =
    (∫ w, D i w * W₀ i w ∂μ) + ∫ w, D i w * (W w-W₀ i w) ∂μ
  rw [← integral_add hFirst hSecond]
  apply integral_congr_ae
  filter_upwards with w
  ring

end LevyProbe
