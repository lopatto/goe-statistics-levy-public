module

public import Gaussian.LSYDeformedRaisedContourTestData
public import Gaussian.ShiftHelfferSignedArea
public import Gaussian.DeformedShiftT2PhaseContourBalance
public import Gaussian.DeformedShiftT2PhaseNativeCoefficients
public import Gaussian.DeformedShiftT2PhaseNativePower
public import Gaussian.DeformedShiftT2NativePhasePointwise
public import Gaussian.DeformedShiftT2PhaseAreaHolomorphy
public import Gaussian.DeformedShiftHolomorphicLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured phase replacement error in the original central native area. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval NNReal

namespace LevyProbe

set_option maxHeartbeats 850000 in
/-- The actual full-inner phase substitution error is small in the
central native area at the exact common raised height. -/
theorem exists_eventually_lsy_deformed_actual_phase_area_of_reflection
    {δ ω₁ ωℓ κ σ A : ℝ} (hδ : 0 < δ) (hω : 0 < ω₁) (hκ : 0 ≤ κ)
    (hJump : ω₁ < ωℓ) (hGap : ω₁+κ < 9*ω₁/5) (hω₃ : 9*ω₁/5 < 1)
    (hσ : 0 ≤ σ) (hσδ : σ ≤ δ) (hReserve : 5*δ+σ < ω₁/10) (hA : 1 < A)
    {density : ℝ≥0} (hρ : 0 < density)
    (hReflect : ∀ (n : ℕ) (u : UpperEntries n) (t : ℝ), 0 ≤ t →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) → ∀ (f χ : ℝ → ℝ),
      ContDiff ℝ 2 f → ContDiff ℝ 1 χ → HasCompactSupport f → HasCompactSupport χ →
      ∀ e > (0:ℝ), (∀ y ∈ Ioo (-e) e, χ y = 1) → (∀ y, χ (-y) = χ y) →
      ∀ (s : ℝ) (z : ℂ), z.im ≠ 0 →
        let F (s : ℝ) (z : ℂ) := deformedShiftT2PhaseCovarianceComplex (gaussianFrom u t) f s z/
          (1-deformedShiftExpectedSchurResponse u t z)-deformedShiftT2SolvedFullArea u t f χ s z
        F s (conj z) = conj (F (-s) z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let M := ((2*n-1:ℕ):ℝ)
      let compression := N/M
      let time := Real.toNNReal (M^(ω₁-1)/compression)
      let cutoff := Real.toNNReal (M^ωℓ/(N*(density:ℝ)))
      let rInner := M^(ω₁+κ-1)/compression
      let t := N^(9*ω₁/5-1)
      let low := N^(4*δ-1)
      let ε := N^(5*δ-1)
      let h := 1/(32*A^2)
      ∀ (u : UpperEntries n) (r P : ℝ), 0 < r → r ≤ 1 → 1 ≤ P →
        RegularAt u 0 r low 10 A → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ s : ℝ, |s| ≤ N^σ →
          let R := N^P
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
          let χ := scaledShiftCutoff R
          let D := Icc (-(r/4)) (r/4) ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h}
          let F (z : ℂ) := deformedShiftT2PhaseCovarianceComplex (gaussianFrom u t) f s z/
            (1-deformedShiftExpectedSchurResponse u t z)-deformedShiftT2SolvedFullArea u t f χ s z
          ‖∫ p in D, helfferDbarTwice f χ p.1 p.2*F ((p.1:ℂ)+(p.2:ℂ)*Complex.I)‖ ≤ N^(-c) := by
  let γ : ℝ := min 1 ((1/A)/(A*(1+(4*A^2)^2)))/2
  have hγ : 0 < γ := by unfold γ; positivity
  have hA₀ := zero_lt_one.trans hA
  have hδ₄ : δ < 1/4 := by linarith only [hReserve,hσ,hω₃]
  have hRateU : 2*σ+δ < ω₁/10 := by linarith only [hReserve,hσδ,hδ]
  have hRateV : σ+2*δ < ω₁/2 := by linarith only [hReserve,hω,hδ]
  have hRateD : 2*σ < 29 := by linarith only [hReserve,hδ,hω₃,hσδ]
  obtain ⟨B,hB,V₀,hV₀,hData⟩ := exists_eventually_lsy_deformed_raised_contour_test_data
    hδ hω hκ hJump hGap hω₃ hσ hReserve hA hρ
  obtain ⟨W,hW,C,hC,Cₐ,hCₐ,hPoint⟩ :=
    eventually_norm_deformedShiftT2_native_phase_sub_fullArea_le hδ hδ₄ hA
  obtain ⟨_,_,_,_,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  obtain ⟨U₁,V₁,D₁,hU₁,hV₁,hD₁,hCoeff⟩ := exists_deformedShiftT2_phase_native_coefficients
    (B:=B) (Cₐ:=Cₐ) hA.le hγ hW.le hC.le hV₀.le
  obtain ⟨c,hc,hPower⟩ := exists_eventually_deformedShiftT2_phase_native_power
    hδ hω hσ hRateU hRateV hRateD hA₀.le hB.le hU₁ hV₁ hD₁
  refine ⟨c,hc,?_⟩
  filter_upwards [hData,hPoint,hLoop,hPower] with n hData hPoint hLoop hPower
  intro N M compression time cutoff rInner t low ε h u r P hr hr₁ hP hReg htWidth hu s hs R f χ D F₀
  obtain ⟨hN₁,hEll,hFloor,hεq,hqt,hth,hData⟩ := hData
  obtain ⟨hη,hWin,htLow,hReg',hf,hχ,hEven,hSup,ha,hb,hFlat,hFlat',hL₁,hL₂,hPhase⟩ :=
    hData u r P hr hr₁ hP hReg htWidth hu
  obtain ⟨_,hLoop⟩ := hLoop
  obtain ⟨ht,_,_,_,hLoop⟩ := hLoop u 0 r low t hr hr₁ hη hWin hReg' htLow htWidth hu
  have hN := zero_lt_one.trans_le hN₁
  let q : ℝ := time
  have hε := hEll.trans_le hFloor
  have hq := hε.trans_le hεq
  have hεh := hεq.trans (hqt.trans hth)
  have hNq : 1 ≤ N*q := calc
    _ ≤ N^(5*δ) := Real.one_le_rpow hN₁ (by positivity)
    _ = N*ε := by unfold ε; nth_rw 2 [← Real.rpow_one N]; rw [← Real.rpow_add hN]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hεq hN.le
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hχS : HasCompactSupport χ := hasCompactSupport_scaledShiftCutoff hR
  have hfS : HasCompactSupport f := hχS.mul_right
  have hFlat₀ (y : ℝ) (hy : y ∈ Ioo (-R) R) : χ y = 1 :=
    scaledShiftCutoff_eq_one hR (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  have hab : -(r/4) ≤ r/4 := by linarith only [hr]
  have hH : h = 1/(16*A^2)/2 := by unfold h; ring
  have hh₁ : h ≤ 1 := by
    unfold h
    exact (div_le_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hA.le (n:=2)])
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let F (s : ℝ) (z : ℂ) := deformedShiftT2PhaseCovarianceComplex μ f s z/
    (1-deformedShiftExpectedSchurResponse u t z)-deformedShiftT2SolvedFullArea u t f χ s z
  let S : Set ℂ := {z | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hS : IsOpen S := isOpen_deformedShiftSchurStability_nonzero u hu ht.le
  let w (p : ℝ × ℝ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hRe (p : ℝ × ℝ) : (w p).re = p.1 := by simp [w,Complex.mul_re]
  have hIm (p : ℝ × ℝ) : (w p).im = p.2 := by simp [w,Complex.mul_im]
  have hRoom (p : ℝ × ℝ) (hp : p ∈ D) : w p ∈ S := by
    have hx : (w p).re ∈ Icc (0-r/4) (0+r/4) := by
      rw [hRe,zero_sub,zero_add]
      exact hp.1
    have hy₁ : 2*N^(4*δ-1) ≤ |(w p).im| := by rw [hIm]; exact hFloor.trans hp.2.1
    have hy₂ : |(w p).im| ≤ 1/(16*A^2)/2 := by rw [hIm,← hH]; exact hp.2.2
    obtain ⟨hz,_,_,_,_,_,_,_,_,_,_,hStab,_⟩ := hLoop (w p) hx hy₁ hy₂
    exact ⟨abs_pos.mp hz,norm_pos_iff.mp (hγ.trans_le hStab)⟩
  have hRect (x : ℝ) (hx : x ∈ [[-(r/4),r/4]]) (y : ℝ) (hy : y ∈ [[ε,h]]) : w (x,y) ∈ S := by
    rw [uIcc_of_le hab] at hx
    rw [uIcc_of_le hεh] at hy
    refine hRoom (x,y) ⟨hx,?_⟩
    change ε ≤ |y| ∧ |y| ≤ h
    rw [abs_of_pos (hε.trans_le hy.1)]
    exact ⟨hy.1,hy.2⟩
  have hHol (s : ℝ) : DifferentiableOn ℂ (F s) S := by
    have hSubset : S ⊆ {z : ℂ | z.im ≠ 0} := fun _ hz => hz.1
    have hQ : DifferentiableOn ℂ (fun z => 1-deformedShiftExpectedSchurResponse u t z) S :=
      (differentiableOn_const _).sub ((differentiableOn_deformedShiftExpectedSchurResponse u hu ht.le).mono hSubset)
    have hRaw := (differentiableOn_deformedShiftT2PhaseCovarianceComplex μ hf.continuous.measurable s).mono hSubset
    exact (hRaw.div hQ (fun _ hz => hz.2)).sub
      (differentiableOn_deformedShiftT2SolvedFullArea u hu ht.le s hf hχ hfS hχS hR hFlat₀ hEven)
  let U := U₁ * |s|^2 * N^δ/q
  let V := V₁ * |s| * N^(2*δ)/Real.sqrt (N*q)
  let D₀ := D₁ * |s|^2 * N^(-29:ℝ)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hPoint' (v : ℝ) (hv : v ∈ ({s,-s} : Set ℝ)) (x : ℝ) (hx : x ∈ [[-(r/4),r/4]])
      (y : ℝ) (hy : y ∈ [[ε,h]]) :
      ‖F v (w (x,y))‖ ≤ deformedShiftT2PhaseHeightProfile N t A U V D₀ y := by
    rw [uIcc_of_le hab] at hx
    rw [uIcc_of_le hεh] at hy
    have hy₀ := hε.trans_le hy.1
    have hZ : 0 < (w (x,y)).im := by rw [hIm]; exact hy₀
    have hx' : (w (x,y)).re ∈ Icc (0-r/4) (0+r/4) := by rwa [hRe,zero_sub,zero_add]
    have hZ₁ : 2*N^(4*δ-1) ≤ (w (x,y)).im := by rw [hIm]; exact hFloor.trans hy.1
    have hZ₂ : (w (x,y)).im ≤ 1/(16*A^2)/2 := by rw [hIm,← hH]; exact hy.2
    have h := hPoint u 0 r low t hr hr₁ hη hWin hReg' htLow htWidth hu hf hχ hfS hχS hSup hR hFlat₀ hEven
      (show 0 ≤ V₀/(N*q) by positivity) hPhase v (w (x,y)) hZ hx' hZ₁ hZ₂
    change ‖F v (w (x,y))‖ ≤ _ at h
    rw [hIm,show y+t*(1/A)/2 = y+t/(2*A) by ring] at h
    have hAbs : |v| = |s| := by
      simp only [mem_insert_iff,mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · rfl
      · exact abs_neg _
    have hh := hCoeff hN₁ hδ.le ht hq hNq hy₀ (s:=v)
    rw [hAbs] at h
    refine h.trans ?_
    dsimp only at hh
    rw [hAbs] at hh
    exact hh
  have hCont := norm_integral_deformedShiftT2_phase_paired_contour_le hf hχ hEven hab hε hεq hqt hth
    hN hA₀ hB.le hU hV hD₀ ha hb hFlat hFlat' hL₁ hL₂ hS hRect (fun v _ => hHol v)
    (hReflect n u t ht.le hu f χ hf hχ hfS hχS R hR hFlat₀ hEven s) hPoint'
  rw [helfferDbarTwiceTwoSignIntegral_eq_area hf hχ hab hε hεh (hHol s).continuousOn hRoom] at hCont
  exact hCont.trans (hPower h s U V D₀ hqt hth hh₁ hs hU hV hD₀ le_rfl le_rfl le_rfl)

end LevyProbe
