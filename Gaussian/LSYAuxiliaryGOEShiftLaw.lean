module

public import Gaussian.LSYNativePaddedShiftClock
public import Gaussian.LSYGOEClassicalShiftCentering

/-! The actual auxiliary GOE shift has its centered Gaussian comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- Subtracting a deterministic classical reference translates the
Gaussian mean exactly and preserves the characteristic error. -/
theorem norm_charFun_map_sub_const_sub_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (a m s : ℝ) (v : ℝ≥0) :
    ‖charFun (μ.map (fun w => X w-a)) s-charFun (gaussianReal (m-a) v) s‖ =
      ‖charFun (μ.map X) s-charFun (gaussianReal m v) s‖ := by
  have hXmap : μ.map (fun w => X w-a) = (μ.map X).map (fun x : ℝ => x+(-a)) := by
    have hm : Measurable (fun x : ℝ => x+(-a)) := measurable_id.add_const _
    rw [Measure.map_map hm hX]
    exact congrArg (fun f => μ.map f) (funext fun w => sub_eq_add_neg (X w) a)
  have hΓmap : (gaussianReal m v).map (fun x : ℝ => x+(-a)) = gaussianReal (m-a) v := by
    simpa only [sub_eq_add_neg] using (gaussianReal_map_add_const (μ:=m) (v:=v) (-a))
  rw [hXmap,← hΓmap,charFun_map_add_const,charFun_map_add_const,← sub_mul,norm_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one]

/-- The deterministic semicircle compensation is bounded uniformly in
the exact native parity and preserves the bounded-clock GOE law. -/
theorem eventually_goe_auxiliaryCenteredShift_gaussian_log_bounds
    {q α ωℓ δ : ℝ} (hq : 0 < q) (hq' : q < 1/128) (hα : 0 < α)
    (hSlack : α < 1-64*q) (hJump : 64*q < ωℓ) (hδ : 0 < δ)
    {density : ℝ≥0} (hρ : 0 < density) :
    let M (n : ℕ) := ((2*n-1:ℕ):ℝ)
    let compression (n : ℕ) := (n:ℝ)/(M n)
    let time (n : ℕ) := Real.toNNReal ((M n)^(64*q-1)/(compression n))
    let cutoff (n : ℕ) := Real.toNNReal ((M n)^ωℓ*((M n)*(density:ℝ))⁻¹/(compression n))
    let r (n : ℕ) := (M n)^(64*q+α-1)/(compression n)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let g := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let A := ∑ i : Fin n, g (lsyGOEClassicalLocation i)
      let ζ (w : UpperEntries n) := shiftSpectralStatistic g w-A
      let μ := goe n
      let m := (∫ w, shiftSpectralStatistic f w ∂μ)-A
      let v := goeShiftGaussianVariance f
      Measurable ζ ∧ c*Real.log (n:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ C*Real.log (n:ℝ) ∧
      |m| ≤ C*(n:ℝ)^δ ∧ ∀ s : ℝ, |s| ≤ (n:ℝ)^q →
        ‖charFun (μ.map ζ) s-charFun (gaussianReal m v) s‖ ≤ C*(n:ℝ)^(-3*q) := by
  intro M compression time cutoff r
  obtain ⟨c,C,hc,hC,hGOE⟩ := eventually_goe_nativePaddedShift_gaussian_log_bounds hq hq' hα hSlack hJump hδ hρ
  refine ⟨c,C+1,hc,by positivity,?_⟩
  filter_upwards [hGOE,eventually_gt_atTop (0:ℕ)] with n hGOE hn
  intro f g A ζ μ m v
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hM : 0 < M n := Nat.cast_pos.mpr (by omega)
  have hComp : 0 < compression n := div_pos hN hM
  have hρ' : 0 < (density:ℝ) := hρ
  have ht : 0 < time n := by
    apply Real.toNNReal_pos.mpr
    exact div_pos (Real.rpow_pos_of_pos hM _) hComp
  have hcut : 0 < cutoff n := by
    apply Real.toNNReal_pos.mpr
    positivity
  have hRaw : Continuous g := by
    let χ (x : ℝ) := scaledShiftCutoff (r n) ((density:ℝ)*x)
    have hχ : Continuous χ := (contDiff_scaledShiftCutoff _).continuous.comp (continuous_const.mul continuous_id)
    have hp := (contDiff_truncatedCauchyLebesgueDensity ht hρ hcut).continuous
    exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cutoffShiftPrimitive hχ hp x).continuousAt
  have hStat := measurable_shiftSpectralStatistic (n:=n) hRaw.measurable
  have hBound : |A| ≤ 1 := by
    have hSame : (fun x : ℝ => scaledShiftCutoff (r n) ((density:ℝ)*x)) = scaledShiftCutoff (r n/(density:ℝ)) := by
      funext x
      unfold scaledShiftCutoff
      congr 1
      have hr : 0 < r n := div_pos (Real.rpow_pos_of_pos hM _) hComp
      field_simp [hr.ne',hρ'.ne']
    unfold A g goeShiftRawHeatProfileTest
    rw [hSame]
    exact abs_sum_lsyGOEClassicalLocation_heat_primitive_le_one hn ht hρ hcut _
  obtain ⟨hLo,hHi,hM₀,hCLT⟩ := hGOE
  refine ⟨hStat.sub_const _,hLo,hHi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.log_nonneg hN₁)),?_,?_⟩
  · let m₀ := ∫ w, shiftSpectralStatistic f w ∂μ
    have hTri : |m| ≤ |m₀|+|A| := by
      simpa only [m,m₀,sub_zero,zero_sub,abs_neg] using abs_sub_le m₀ 0 A
    have hPow : 1 ≤ (n:ℝ)^δ := Real.one_le_rpow hN₁ hδ.le
    exact hTri.trans ((add_le_add hM₀ (hBound.trans hPow)).trans_eq (by ring))
  · intro s hs
    have h := norm_charFun_map_sub_const_sub_gaussianReal_eq μ hStat A
      (∫ w, shiftSpectralStatistic f w ∂μ) s v
    change ‖charFun (μ.map ζ) s-charFun (gaussianReal m v) s‖ = _ at h
    rw [h]
    exact (hCLT s hs).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hN.le _))

end LevyProbe
