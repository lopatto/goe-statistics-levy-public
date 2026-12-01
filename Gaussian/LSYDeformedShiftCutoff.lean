module

public import Gaussian.DeformedShiftPhysicalPrimitive
public import Gaussian.ShiftCharacteristicGoodEvent
public import Gaussian.PolynomialSpectrumBound
public import Gaussian.LSYPaddedShiftPrimitiveDilation
public import Gaussian.GOERigidityAdapter
import Gaussian.ShiftMesoscopicTestBounds

/-! The distant compact cutoff preserves the actual deformed phase up to its spectral tail.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- Translating a real-valued statistic changes only the unit phase of
its characteristic function. -/
theorem norm_charFun_map_statistic_sub_const
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Ω → ℝ} (hF : Measurable F) (a ξ : ℝ) :
    ‖charFun (P.map (fun w => F w-a)) ξ‖ = ‖charFun (P.map F) ξ‖ := by
  let μ := P.map F
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  rw [show P.map (fun w => F w-a) = μ.map (fun y => y+(-a)) by
    unfold μ
    have hAdd : Measurable (fun y : ℝ => y+(-a)) := measurable_id.add_const _
    rw [Measure.map_map hAdd hF]
    exact congrArg (fun g => P.map g) (funext fun w => sub_eq_add_neg (F w) a),
    charFun_map_add_const,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

/-- The cutoff radius in labels is the physical radius multiplied by
the reference density. -/
theorem goeShiftRawHeatProfileTest_eq_physical_cutoff
    {time density cutoff : ℝ≥0} (hρ : 0 < density) (r : ℝ) :
    goeShiftRawHeatProfileTest time density cutoff ((density:ℝ)*r) =
      cutoffShiftPrimitive (scaledShiftCutoff r) (truncatedCauchyLebesgueDensity time density cutoff) := by
  unfold goeShiftRawHeatProfileTest
  have hρ' : 0 < (density:ℝ) := hρ
  rw [show (fun x => scaledShiftCutoff ((density:ℝ)*r) ((density:ℝ)*x)) =
    scaledShiftCutoff r from funext fun x => scaledShiftCutoff_mul_radius_apply hρ' r x]

/-- The native ordered sample and the manuscript enumeration give exactly
the same linear statistic, including repeated eigenvalues. -/
theorem shiftSpectralStatistic_eq_sum_ascending {n : ℕ} (f : ℝ → ℝ) (x : UpperEntries n) :
    shiftSpectralStatistic f x = ∑ j, f (ascendingGOEEigenvalue x j) := by
  obtain ⟨σ,hσ⟩ := exists_perm_ascendingGOEEigenvalue x
  simp only [shiftSpectralStatistic,hσ,Function.comp_apply]
  exact (Equiv.sum_comp σ (fun i => f (eigenvalue x i))).symm

theorem continuous_goeShiftRawHeatProfileTest
    {time density cutoff : ℝ≥0} (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff)
    (r : ℝ) : Continuous (goeShiftRawHeatProfileTest time density cutoff r) := by
  let χ (x : ℝ) := scaledShiftCutoff r ((density:ℝ)*x)
  have hχ : ContDiff ℝ 1 χ := ((contDiff_scaledShiftCutoff r).comp
    (contDiff_const.mul contDiff_id)).of_le (by simp)
  exact (contDiff_two_cutoffShiftPrimitive hχ
    ((contDiff_truncatedCauchyLebesgueDensity ht hρ hc).of_le (by simp))).continuous

/-- The actual uncut native phase and the compact test used in Section 6
are equal throughout the original polynomial spectral corridor. The
characteristic error is uniform over all frequencies and all centers. -/
theorem eventually_norm_charFun_gaussianFrom_growingRaw_sub_raw_le
    {A D : ℝ} (hA : 1 < A) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let R := N^(A+3)
      ∀ (u : UpperEntries n) (s : ℝ), 0 ≤ s → s ≤ 1 →
        ‖Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (symmetricFill u)‖ ≤ N^A →
        ∀ {time density cutoff : ℝ≥0}, 0 < time → 0 < density → 0 < cutoff → ∀ r a ξ : ℝ,
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
          let g := goeShiftRawHeatProfileTest time density cutoff r
          ‖charFun ((gaussianFrom u s).map (fun x => shiftSpectralStatistic f x-a)) ξ-
            charFun ((gaussianFrom u s).map (fun x => shiftSpectralStatistic g x-a)) ξ‖ ≤ 2*N^(-D) := by
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_gaussianFrom_opNorm_le_add_square_powerTail D]
    with n hn hTail
  intro N R u s hs hs₁ hu time density cutoff ht hρ hc r a ξ f g
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 2).trans hN₂
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  let Aop (x : UpperEntries n) := ‖Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (symmetricFill x)‖
  let S := {x : UpperEntries n | Aop x ≤ R}
  have hS : MeasurableSet S := (isClosed_le (continuous_symmetricFill_opNorm n) continuous_const).measurableSet
  have hCap : Aop u+N^2 ≤ R := calc
    _ ≤ N^A+N^2 := add_le_add hu le_rfl
    _ ≤ N^(A+2)+N^(A+2) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith))
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN₁ (by simp; linarith))
    _ ≤ N*N^(A+2) := by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hN₂ (Real.rpow_nonneg hN.le _)
    _ = R := by unfold R; nth_rw 1 [← Real.rpow_one N]; rw [← Real.rpow_add hN]; congr 1; ring
  have hTail' : (gaussianFrom u s).real Sᶜ ≤ N^(-D) :=
    (measureReal_mono (s₂:={x | Aop u+N^2 < Aop x}) (fun x hx =>
      hCap.trans_lt ((not_le).mp (show ¬ Aop x ≤ R from hx)))).trans (hTail u hs hs₁)
  have hg : Continuous g := continuous_goeShiftRawHeatProfileTest ht hρ hc r
  have hf : Continuous f := (contDiff_scaledShiftCutoff R).continuous.mul hg
  have hEq : EqOn (fun x => shiftSpectralStatistic f x-a) (fun x => shiftSpectralStatistic g x-a) S := by
    intro x hx
    change (∑ i, f (eigenvalue x i))-a = (∑ i, g (eigenvalue x i))-a
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact deformedShiftGrowingRawHeatProfileTest_eq_raw time density cutoff r hR
      ((abs_eigenvalue_le_symmetricFill_opNorm x i).trans hx)
  exact (norm_charFun_map_sub_le_of_eqOn (μ:=gaussianFrom u s)
    ((measurable_shiftSpectralStatistic hf.measurable).sub_const _)
    ((measurable_shiftSpectralStatistic hg.measurable).sub_const _) hS hEq ξ).trans
    (mul_le_mul_of_nonneg_left hTail' zero_le_two)

end LevyProbe
