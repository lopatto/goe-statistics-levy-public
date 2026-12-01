module

public import Gaussian.LSYDeformedRaisedContourTestData
public import Gaussian.ShiftHighHorizontalArea
public import Gaussian.ShiftHighHorizontalPowers
public import Gaussian.DeformedShiftHighPhaseCovariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual high horizontal part of the native characteristic area. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- The same actual phase and growing heat test have a power-small
high horizontal integral immediately above the central strip. -/
theorem exists_eventually_lsy_deformed_actual_high_horizontal
    {δ ω₁ ωℓ κ A P : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hκ : 0 ≤ κ)
    (hJump : ω₁ < ωℓ) (hGap : ω₁+κ < 9*ω₁/5) (hω₃ : 9*ω₁/5 < 1)
    (hReserve : 5*δ < ω₁/10) (hA : 1 < A) (hP : 1 ≤ P)
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let compression := N/M
      let time := Real.toNNReal (M^(ω₁-1)/compression)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(density:ℝ)))
      let rInner := M^(ω₁+κ-1)/compression
      let t := N^(9*ω₁/5-1)
      let low := N^(4*δ-1)
      let h := 1/(32*A^2)
      let R := N^P
      ∀ (u : UpperEntries n) (r : ℝ), 0 < r → r ≤ 1 →
        RegularAt u 0 r low 10 A → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ s : ℝ,
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
          let χ := scaledShiftCutoff R
          let μ := gaussianFrom u t
          let F := shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s)
          ‖∫ p in Icc (-(r/4)) (r/4) ×ˢ {y : ℝ | h ≤ |y|}, shiftHighHorizontalIntegrand f χ F p‖ ≤ N^(-c) := by
  let h₀ : ℝ := 1/(64*A^2)
  let h₁ : ℝ := 1/(32*A^2)
  have hA₀ := zero_lt_one.trans hA
  have hh₀ : 0 < h₀ := by unfold h₀; positivity
  have hh₁ : 0 < h₁ := by unfold h₁; positivity
  have hRes : 5*δ+(0:ℝ) < ω₁/10 := by simpa only [add_zero] using hReserve
  obtain ⟨B,hB,_,_,hData⟩ := exists_eventually_lsy_deformed_raised_contour_test_data
    hδ hω hκ hJump hGap hω₃ (le_refl 0) hRes hA hρ
  obtain ⟨D,hD,hHigh⟩ := eventually_norm_deformedShiftComplexCovariance_le_large_height hh₀
  obtain ⟨c,hc,hPower⟩ := exists_eventually_shiftHighHorizontal_power hδ hh₁
    (zero_lt_one.trans_le hP) hB.le (show 0 ≤ 4*D by positivity)
  have hTC : Tendsto (fun n : ℕ => (n:ℝ)^(9*ω₁/5-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hω₃)).comp tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ => (n:ℝ)^(-(1-9*ω₁/5))) atTop (𝓝 0) at h
    simpa only [neg_sub] using h
  have hQ : 0 < min 1 (h₀^2/4) := lt_min zero_lt_one (by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [hData,hHigh,hPower,hTC.eventually (Iic_mem_nhds hQ)] with n hData hHigh hPower hSmall
  intro N M compression time cutoff rInner t low h R u r hr hr₁ hReg htWidth hu s f χ μ F
  obtain ⟨hN₁,_,_,_,_,_,hData⟩ := hData
  obtain ⟨_,_,_,_,hf,hχ,_,_,ha,hb,_,_,hL,_⟩ := hData u r P hr hr₁ hP hReg htWidth hu
  obtain ⟨hR,hPower⟩ := hPower
  have hN := zero_lt_one.trans_le hN₁
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have hT : N⁻¹ ≤ t := by
    rw [← Real.rpow_neg_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hω])
  have hSmall' : t ≤ min 1 (h₀^2/4) := hSmall
  let p := shiftSpectralPhase μ f s
  have hp : Measurable p := measurable_shiftSpectralPhase μ hf.continuous.measurable s
  have hp₁ (w : UpperEntries n) : ‖p w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0} :=
    differentiableOn_shiftComplexResolventCovariance hp zero_le_one hp₁
  have hDeriv := (hHigh u hu t hT hSmall' p hp hp₁).2
  let K := 4*D*Real.sqrt t*(Real.log N)^4
  have hK : 0 ≤ K := by unfold K; positivity
  have hab : -(r/4) ≤ r/4 := by linarith only [hr]
  have hR₀ : 0 < R := Real.rpow_pos_of_pos hN _
  have hh : 2*h₀ = h := by unfold h₀ h; ring
  have hPoint (x : ℝ) (_ : x ∈ Set.uIcc (-(r/4)) (r/4)) (y : ℝ) (hy : h ≤ |y|) :
      ‖deriv F ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ K/y^2 := by
    let z := (x:ℂ)+(y:ℂ)*Complex.I
    have hIm : z.im = y := by simp [z,Complex.mul_im]
    have ha : 2*h₀ ≤ |z.im| := by rwa [hh,hIm]
    have hBound := hDeriv z ha
    rw [hIm,sq_abs] at hBound
    exact hBound.trans_eq (by unfold K N; ring)
  have hAbs (y : ℝ) : |χ y| ≤ 1 := by
    have h := scaledShiftCutoff_mem_Icc R y
    rw [abs_of_nonneg h.1]
    exact h.2
  exact (norm_integral_shiftHighHorizontal_high_area_le hf hχ.continuous hab hh₁ hR hAbs
    (fun y hy => scaledShiftCutoff_eq_zero hR₀ hy) ha hb hK hL hF hPoint).trans
    (hPower t r K ht.le hr.le hr₁ htWidth hK le_rfl)

end LevyProbe
