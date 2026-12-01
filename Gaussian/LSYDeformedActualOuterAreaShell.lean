module

public import Gaussian.DeformedShiftActualNearAxis
public import Gaussian.DeformedShiftActualVerticalCutoff
public import Gaussian.LSYDeformedActualHighHorizontal
public import Gaussian.ShiftHelfferFlatAreaParts
public import Gaussian.ShiftHelfferFullAreaPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smallness of the four outer contributions on the original native clock. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- The signed full-area contour differs from its central part by four
terms with a common positive power rate, for the actual measured phase. -/
theorem exists_eventually_lsy_deformed_actual_outer_area_shell
    {δ ω₁ ωℓ α A B : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hα : 0 ≤ α)
    (hJump : ω₁ < ωℓ) (hGap : ω₁+α < 9*ω₁/5) (hω₃ : 9*ω₁/5 < 1)
    (hReserve : 5*δ < ω₁/10) (hA : 1 < A) (hB : 1 < B)
    {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let compression := N/M
      let q := Real.toNNReal (M^(ω₁-1)/compression)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(ρ:ℝ)))
      let rInner := M^(ω₁+α-1)/compression
      let t := N^(9*ω₁/5-1)
      let η₀ := N^(4*δ-1)
      let ε := N^(5*δ-1)
      let h := 1/(32*B^2)
      let R := N^(A+B+3)
      ∀ (u : UpperEntries n) (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 → N^(δ-1) ≤ η₀ →
        N^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 10 B →
        N^δ*η₀ ≤ t → t ≤ N^(-δ)*r₀^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ s : ℝ,
        let f := deformedShiftGrowingRawHeatProfileTest q ρ cutoff rInner R
        let χ := scaledShiftCutoff R
        let μ := gaussianFrom u t
        let W := shiftSpectralPhase μ f s
        let Z := shiftComplexResolventCovariance μ W
        let X := shiftHighHorizontalIntegrand f χ Z
        let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2
        let V (p : ℝ × ℝ) := helfferDbarTwiceVertical f χ p.1 p.2*Z ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
        let low := {p : ℝ × ℝ | |p.2| ≤ ε}
        let high := Icc (-(r₀/4)) (r₀/4) ×ˢ {y : ℝ | h ≤ |y|}
        let exterior := (Iic (-(r₀/4)) ∪ Ici (r₀/4)) ×ˢ {y : ℝ | ε ≤ |y|}
        let retained := {p : ℝ × ℝ | ε ≤ |p.2|}
        ‖∫ p in low,F p‖+‖∫ p in high,X p‖+‖∫ p in exterior,X p‖+
          ‖∫ p in retained,V p‖ ≤ C*N^(-c) := by
  let P := A+B+3
  let h : ℝ := 1/(32*B^2)
  have hP : 1 ≤ P := by unfold P; linarith only [hA,hB]
  have hh : 0 < h := by unfold h; positivity
  have hh₁ : h < 1 := by
    unfold h
    exact (div_lt_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hB.le (n:=2)])
  have hδ₄ : δ < 1/4 := by linarith only [hReserve,hω₃]
  have hPδ : 5*δ < P := by linarith only [hReserve,hω₃,hP]
  have hρ' : 0 < (ρ:ℝ) := hρ
  obtain ⟨C₁,hC₁,c₁,hc₁,hNear⟩ := exists_eventually_deformedShift_actualNearAxisPower
    (P:=P) hδ hδ₄ hB (show 10*δ < ω₁ by linarith only [hReserve,hω]) hPδ hρ
  obtain ⟨c₂,hc₂,hHigh⟩ := exists_eventually_lsy_deformed_actual_high_horizontal
    hδ hω hα hJump hGap hω₃ hReserve hB hP hρ
  obtain ⟨c₃,C₃,hc₃,hC₃,hExterior⟩ := exists_deformedShift_actualHorizontalExteriorPower hA hB hρ
  obtain ⟨C₄,hC₄,c₄,hc₄,hVertical⟩ := exists_deformedShift_actualVerticalCutoffPower hA hB hρ
  obtain ⟨_,_,_,_,hData⟩ := exists_eventually_lsy_deformed_raised_contour_test_data
    hδ hω hα hJump hGap hω₃ (le_refl (0:ℝ)) (by simpa only [add_zero] using hReserve) hB hρ
  have hScales := eventually_lsy_nativePreimage_profile_scales hω hα hJump hGap hω₃
    (ξ:=5*δ) (by linarith only [hReserve,hω]) hρ h hh
  let c := min (min c₁ c₂) (min c₃ c₄)
  refine ⟨C₁+1+C₃+C₄,by linarith only [hC₁,hC₃,hC₄],c,
    lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄),?_⟩
  filter_upwards [hNear,hHigh,hData,hScales,eventually_gt_atTop (0:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 8 hδ,
    eventually_shortRangeConstant_le_nat_rpow (1/(ρ:ℝ)) (show 0 < (1:ℝ) by norm_num)]
    with n hNear hHigh hData hScales hn hEight hRρ
  intro N M compression q cutoff rInner t η₀ ε H R u r₀ hr₀ hr₁ hη hWin hReg htLo htHi hDiag s f χ μ W Z X F V low high exterior retained
  obtain ⟨_,_,hFloor,_,_,htH,hData⟩ := hData
  obtain ⟨hq,hq₁,hqc,hqr,hqLo,_,_,_,hε,_,hεh,hInner⟩ := hScales
  obtain ⟨_,_,_,hReg',hf,_,_,_,_,_,_,_,_,_,_⟩ := hData u r₀ P hr₀ hr₁ hP hReg htHi hDiag
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hNR : N ≤ R := by
    change N ≤ N^P
    nth_rw 1 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ hP
  have hR₁ : 1 ≤ R := hN₁.trans hNR
  have hεR : ε < R := hεh.trans_lt (hh₁.trans_le hR₁)
  have hρR : 1 ≤ (ρ:ℝ)*R := by
    have hOne : 1 ≤ N*(ρ:ℝ) := (div_le_iff₀ hρ').mp (by simpa only [Real.rpow_one] using hRρ)
    exact hOne.trans ((mul_le_mul_of_nonneg_right hNR hρ'.le).trans_eq (mul_comm _ _))
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht₁ : t ≤ 1 := htH.trans hh₁.le
  have hSmall : N^(-δ) ≤ 1/8 := by
    rw [Real.rpow_neg hN.le]
    simpa only [one_div] using inv_anti₀ (show (0:ℝ) < 8 by norm_num) hEight
  have htr : t ≤ r₀/8 := htHi.trans (calc
    _ ≤ (1/8)*r₀^2 := mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)
    _ ≤ r₀/8 := by nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hr₁)])
  have hInner' : 2*rInner < (ρ:ℝ)*(r₀/4) := by
    have hh' : 2*rInner/(ρ:ℝ) < r₀/4 :=
      (hInner.trans htr).trans_lt (by linarith only [hr₀])
    exact ((div_lt_iff₀ hρ').mp hh').trans_eq (mul_comm _ _)
  have hLow : ‖∫ p in low,F p‖ ≤ C₁*N^(-c₁) :=
    hNear u r₀ η₀ t hr₀ hr₁ hη hWin hReg' htLo htHi hDiag hFloor hεh hεR hρR
      q cutoff rInner hq hq₁ hqc hqr hqLo hInner' s
  have hHigh' : ‖∫ p in high,X p‖ ≤ N^(-c₂) := hHigh u r₀ hr₀ hr₁ hReg htHi hDiag s
  have hInner'' : 2*rInner < (ρ:ℝ)*r₀/4 := hInner'.trans_eq (by ring)
  have hExtEq : exterior = {x : ℝ | r₀/4 ≤ |x|} ×ˢ {y : ℝ | ε ≤ |y|} :=
    shiftHelffer_exterior_symmetric_strip_eq (r₀/4) ε
  have hExt : ‖∫ p in exterior,X p‖ ≤ C₃*N^(-c₃) := by
    rw [hExtEq]
    exact (hExterior hn hq hq₁ hqc hqr hρR hε hInner'' u ht.le ht₁ s).2
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hW : Measurable W := measurable_shiftSpectralPhase μ hf.continuous.measurable s
  have hWB (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hVert : ‖∫ p in retained,V p‖ ≤ C₄*N^(-c₄) := by
    change ‖∫ p in {p : ℝ×ℝ | ε ≤ |p.2|},
      helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2*
        shiftComplexResolventCovariance μ W ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤ _
    rw [integral_helfferDbarTwiceVertical_retained_eq_full hR hεR.le]
    rw [show (fun p : ℝ×ℝ => helfferDbarTwiceVertical f (scaledShiftCutoff R) p.1 p.2*
        shiftComplexResolventCovariance μ W ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) = _ from
      shiftHelfferVertical_complex_eq_real hW zero_le_one hWB hR f]
    exact (hVertical hn hq hq₁ hqc hqr hρR u ht.le ht₁ s).2
  have hp (d : ℝ) (hd : c ≤ d) : N^(-d) ≤ N^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hd)
  have hp₁ := mul_le_mul_of_nonneg_left (hp c₁ ((min_le_left _ _).trans (min_le_left _ _))) hC₁.le
  have hp₂ := hp c₂ ((min_le_left _ _).trans (min_le_right _ _))
  have hp₃ := mul_le_mul_of_nonneg_left (hp c₃ ((min_le_right _ _).trans (min_le_left _ _))) hC₃
  have hp₄ := mul_le_mul_of_nonneg_left (hp c₄ ((min_le_right _ _).trans (min_le_right _ _))) hC₄.le
  calc
    _ ≤ C₁*N^(-c)+N^(-c)+C₃*N^(-c)+C₄*N^(-c) :=
      add_le_add (add_le_add (add_le_add (hLow.trans hp₁) (hHigh'.trans hp₂)) (hExt.trans hp₃)) (hVert.trans hp₄)
    _ = _ := by ring

end LevyProbe
