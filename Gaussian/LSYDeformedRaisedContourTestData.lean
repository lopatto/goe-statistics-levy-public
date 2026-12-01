module

public import Gaussian.DeformedShiftRaisedContourHeight
public import Gaussian.DeformedShiftGrowingCentralTest
public import Gaussian.DeformedShiftNativePrimitiveVariance
public import Gaussian.LSYDeformedNativeProfileScales
public import Gaussian.LSYCenteredInterpolationCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same native test and exact raised area cutoff serve both central contours. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace LevyProbe

set_option maxHeartbeats 600000 in
/-- At the final lower height, the exact preimage heat profile supplies
the test norms, horizontal edges, and genuine centered deletion variance. -/
theorem exists_eventually_lsy_deformed_raised_contour_test_data
    {δ ω₁ ωℓ κ σ A : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hκ : 0 ≤ κ)
    (hJump : ω₁ < ωℓ) (hGap : ω₁+κ < 9*ω₁/5) (hω₃ : 9*ω₁/5 < 1)
    (hσ : 0 ≤ σ) (hReserve : 5*δ+σ < ω₁/10) (hA : 1 < A)
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ B > 0, ∃ V > 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let compression := N/M
      let time := Real.toNNReal (M^(ω₁-1)/compression)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(density:ℝ)))
      let rInner := M^(ω₁+κ-1)/compression
      let t := N^(9*ω₁/5-1)
      let low := N^(4*δ-1)
      let ell := 2*low
      let ε := N^(5*δ-1)
      let h := 1/(32*A^2)
      1 ≤ N ∧ 0 < ell ∧ ell ≤ ε ∧ ε ≤ (time:ℝ) ∧ (time:ℝ) ≤ t ∧ t ≤ h ∧
      ∀ (u : UpperEntries n) (r P : ℝ), 0 < r → r ≤ 1 → 1 ≤ P →
        RegularAt u 0 r low 10 A → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        let R := N^P
        let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
        let χ := scaledShiftCutoff R
        let a := -(r/4)
        let b := r/4
        N^(δ-1) ≤ low ∧ N^(2*δ)*low < r ∧ N^δ*low ≤ t ∧ RegularAt u 0 r low 1 A ∧
        ContDiff ℝ 2 f ∧ ContDiff ℝ 1 χ ∧ Function.Even χ ∧ (∀ x, |f x| ≤ B) ∧
        deriv f a = 0 ∧ deriv f b = 0 ∧ (∀ y ∈ [[ε,h]], χ y = 1) ∧
        (∀ y ∈ [[ε,h]], deriv χ y = 0) ∧ (∫ x in a..b, |deriv f x|) ≤ B ∧
        (∫ x in a..b, |deriv (deriv f) x|) ≤ B/(time:ℝ) ∧
        ∀ i : Fin n,
          (∫ w, (deformedShiftDeletionStatistic (gaussianFrom u t) f i w)^2 ∂gaussianFrom u t) ≤ V/(N*(time:ℝ)) := by
  let h₀ : ℝ := 1/(32*A^2)
  have hA₀ := zero_lt_one.trans hA
  have hh₀ : 0 < h₀ := by unfold h₀; positivity
  have hh₁ : h₀ < 1 := by
    unfold h₀
    exact (div_lt_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hA.le (n:=2)])
  have hδ₄ : δ < 1/4 := by linarith only [hReserve,hσ,hω₃]
  have hρ₀ : 0 < (density:ℝ) := hρ
  have hδω : 5*δ ≤ ω₁ := by linarith only [hReserve,hσ,hω]
  have hResSqrt : 0 < ω₁/2-4*δ := by linarith only [hReserve,hσ,hω]
  have hResClock : 0 < 9*ω₁/5-ω₁ := by linarith only [hω]
  obtain ⟨B₀,hB₀,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_central_contour_inputs hρ
  obtain ⟨V,hV,hVar⟩ := eventually_integral_sq_deformedShiftDeletionStatistic_le_rawHeatProfile hδ hδ₄ hA hρ
  let B := max B₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hB₀B : B₀ ≤ B := le_max_left _ _
  have hScales := eventually_lsy_nativePreimage_profile_scales hω hκ hJump hGap hω₃ (ξ:=ω₁) le_rfl hρ 1 zero_lt_one
  have hHeight := eventually_deformedShift_native_raised_height hδ hδω
  have hTC : Tendsto (fun n : ℕ => (n:ℝ)^(9*ω₁/5-1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hω₃)).comp tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ => (n:ℝ)^(-(1-9*ω₁/5))) atTop (𝓝 0) at h
    simpa only [neg_sub] using h
  refine ⟨B,hB,V,hV,?_⟩
  filter_upwards [hVar,hScales,hHeight,hTC.eventually (Iic_mem_nhds hh₀),eventually_ge_atTop (2:ℕ),
    eventually_shortRangeConstant_le_nat_rpow ((2:ℝ)^ω₁) hResClock,
    eventually_shortRangeConstant_le_nat_rpow 2 hResSqrt,
    eventually_shortRangeConstant_le_nat_rpow 8 hδ,
    eventually_shortRangeConstant_le_nat_rpow (1/(density:ℝ)) (show 0 < (1:ℝ) by norm_num)]
    with n hVar hScales hHeight hth hn hTscale hSqrt hEight hRρ
  intro N M compression time cutoff rInner t low ell ε h
  let q : ℝ := time
  obtain ⟨hEll,hEllε,hεq⟩ := hHeight
  obtain ⟨hTime,hTime₁,hCut,hqR,hqLo,hqHi,_,_,_,_,_,hInner⟩ := hScales
  have hN₁ : 1 < N := by unfold N; exact_mod_cast (show 1 < n by omega)
  have hN := zero_lt_one.trans hN₁
  have hq : 0 < q := hTime
  have hqt : q ≤ t := (show q ≤ (2:ℝ)^ω₁*N^(ω₁-1) from hqHi).trans (calc
    _ ≤ N^(9*ω₁/5-ω₁)*N^(ω₁-1) := mul_le_mul_of_nonneg_right hTscale (Real.rpow_nonneg hN.le _)
    _ = t := by unfold t; rw [← Real.rpow_add hN]; congr 1; ring)
  have hth' : t ≤ h := hth
  have hqh := hqt.trans hth'
  have hEllq := hEllε.trans hεq
  have hεh := hεq.trans hqh
  have hε : 0 < ε := hEll.trans_le hEllε
  have hSmall : N^(-δ) ≤ 1/8 := by
    rw [Real.rpow_neg hN.le]
    simpa only [one_div] using inv_anti₀ (show (0:ℝ) < 8 by norm_num) hEight
  have hLow : N^(δ-1) ≤ low := Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hδ])
  have hLowt : N^δ*low ≤ t := by
    unfold low t
    rw [← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hReserve,hω,hδ,hσ])
  have hWidth : N^(2*δ)*low < t := by
    unfold low t
    rw [← Real.rpow_add hN]
    exact Real.rpow_lt_rpow_of_exponent_lt hN₁ (by linarith only [hReserve,hω,hδ,hσ])
  have hSqrtLo : Real.sqrt (N*N^(ω₁-1)) = N^(ω₁/2) := by
    have hMul : N*N^(ω₁-1) = N^ω₁ := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN,show 1+(ω₁-1)=ω₁ by ring]
    rw [hMul,Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1
    ring
  have hEllN : ell*Real.sqrt (N*q) ≤ q := by
    have hEll' : ell ≤ Real.sqrt (N*q)/N := calc
      _ ≤ N^(ω₁/2-4*δ)*N^(4*δ-1) := mul_le_mul_of_nonneg_right hSqrt (Real.rpow_nonneg hN.le _)
      _ = N^(ω₁/2-1) := by rw [← Real.rpow_add hN]; congr 1; ring
      _ = Real.sqrt (N*N^(ω₁-1))/N := by rw [hSqrtLo,Real.rpow_sub hN,Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqLo hN.le)) hN.le
    calc
      _ ≤ (Real.sqrt (N*q)/N)*Real.sqrt (N*q) := mul_le_mul_of_nonneg_right hEll' (Real.sqrt_nonneg _)
      _ = q := by rw [div_mul_eq_mul_div,← pow_two,Real.sq_sqrt (by positivity),mul_div_cancel_left₀ _ hN.ne']
  refine ⟨hN₁.le,hEll,hEllε,hεq,hqt,hth',?_⟩
  intro u r P hr hr₁ hP hReg htWidth hu R f χ a b
  have htr : t ≤ r/8 := htWidth.trans (calc
    _ ≤ (1/8)*r^2 := mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)
    _ ≤ r/8 := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)])
  have hWin : N^(2*δ)*low < r := hWidth.trans_le (htr.trans (by linarith only [hr]))
  have hReg' := regularAt_height_one_of_ten hReg
  have hInnerR : 2*rInner < (density:ℝ)*(r/4) := by
    have hh : 2*rInner/(density:ℝ) < r/4 :=
      lt_of_le_of_lt (le_trans hInner htr) (by linarith only [hr])
    exact ((div_lt_iff₀ hρ₀).mp hh).trans_eq (mul_comm _ _)
  have hNR : N ≤ R := by
    unfold R
    nth_rw 1 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁.le hP
  have hR₁ : 1 ≤ R := hN₁.le.trans hNR
  have hρR : 1 ≤ (density:ℝ)*R := by
    have hOne : 1 ≤ N*(density:ℝ) := (div_le_iff₀ hρ₀).mp (by simpa only [Real.rpow_one] using hRρ)
    exact hOne.trans ((mul_le_mul_of_nonneg_right hNR hρ₀.le).trans_eq (mul_comm _ _))
  obtain ⟨hf,hχ,hEven,hSup,ha,hb,hFlat,hFlat',hL₁,hL₂⟩ :=
    hTest time cutoff rInner R r ε h hTime hTime₁ hCut hqR hR₁ hρR hr hr₁ hInnerR hε hεh (hh₁.trans_le hR₁)
  have hL : Real.sqrt (N*q) ≤ R := by
    refine (Real.sqrt_le_sqrt ?_).trans ((Real.sqrt_sq hN.le).le.trans hNR)
    rw [sq]
    have hTimeN : q ≤ N := (NNReal.coe_le_coe.mpr hTime₁).trans hN₁.le
    exact mul_le_mul_of_nonneg_left hTimeN hN.le
  have hPhase := hVar u r low t hr hr₁ hLow hWin hReg' hLowt htWidth hu time cutoff rInner R
    hTime hTime₁ hCut hqR hInnerR hEllq hqh (hh₁.trans_le hR₁) hR₁ hρR hL hEllN
  exact ⟨hLow,hWin,hLowt,hReg',hf,hχ,hEven,fun x => (hSup x).trans (le_max_right _ _),
    ha,hb,hFlat,hFlat',hL₁.trans hB₀B,hL₂.trans (div_le_div_of_nonneg_right hB₀B hq.le),hPhase⟩

end LevyProbe
