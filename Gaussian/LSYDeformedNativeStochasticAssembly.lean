module

public import Gaussian.LSYDeformedNativeStochasticArea
public import Gaussian.LSYDeformedNativeSolvedT2Rate
public import Gaussian.LSYDeformedActualOuterAreaShell
public import Gaussian.LSYDeformedActualMeasuredPhaseArea
public import Gaussian.LSYDeformedActualCentralAreas
public import Gaussian.DeformedShiftNativeCovarianceTriangle
import Gaussian.DeformedShiftStableCentralArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Assembly of the actual native stochastic area from the solved T2 error. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The exact signed area partition, actual outer shell, T1, and phase
substitution reduce the full stochastic comparison to the solved T2 area. -/
theorem lsyDeformedNativeStochasticAreaRate_of_solvedT2
    {A ω₀ ω₁ : ℝ} (hA : 1 < A) (hω₀ : ω₀ ≤ 1) (hω : 0 < ω₁)
    (hSep : ω₁ < ω₀/3) (hSolved : LSYDeformedNativeSolvedT2AreaRate A ω₀ ω₁) :
    LSYDeformedNativeStochasticAreaRate A ω₀ ω₁ := by
  unfold LSYDeformedNativeSolvedT2AreaRate LSYDeformedNativeStochasticAreaRate at *
  intro εa ωℓ α δ ρ B hB
  let P := A+B+3
  let h : ℝ := 1/(32*B^2)
  have hP : 1 ≤ P := by unfold P; linarith only [hA,hB]
  have hh₁ : h < 1 := by
    unfold h
    exact (div_lt_one (by positivity)).2 (by nlinarith only [one_le_pow₀ hB.le (n:=2)])
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hω₃ : 9*ω₁/5 < 1 := by linarith only [hω₀,hSep]
  have hδ₄ : δ < 1/4 := by dsimp only [δ]; linarith only [hω₃]
  have hα : 0 < α := by
    dsimp only [α,εa]
    exact div_pos (lt_min (by positivity) (by linarith only [hω,hSep])) (by norm_num)
  have hJump : ω₁ < ωℓ := by dsimp only [ωℓ,α] at *; linarith only [hα]
  have hGap : ω₁+α < 9*ω₁/5 := by
    have h := min_le_left (ω₁/120) ((ω₀/2-ω₁)/64)
    change εa ≤ ω₁/120 at h
    dsimp only [α]
    linarith only [h,hω]
  have hReserve : 5*δ+δ < ω₁/10 := by dsimp only [δ]; linarith only [hω]
  have hShellReserve : 5*δ < ω₁/10 := by linarith only [hReserve,hδ]
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [Real.toNNReal_pos,semicircleDensity_zero]; positivity
  obtain ⟨C₄,hC₄,c₄,hc₄,hSolved⟩ := hSolved B hB
  obtain ⟨C₁,hC₁,c₁,hc₁,hShell⟩ := exists_eventually_lsy_deformed_actual_outer_area_shell
    hδ hω hα.le hJump hGap hω₃ hShellReserve hA hB hρ
  obtain ⟨c₂,hc₂,hCentral⟩ := exists_eventually_lsy_deformed_native_raised_areas
    hδ hω hα.le hJump hGap hω₃ hδ.le hReserve hB hρ
  obtain ⟨c₃,hc₃,hPhase⟩ := exists_eventually_lsy_deformed_actual_phase_area
    hδ hω hα.le hJump hGap hω₃ hδ.le le_rfl hReserve hB hρ
  obtain ⟨_,_,_,_,hData⟩ := exists_eventually_lsy_deformed_raised_contour_test_data
    hδ hω hα.le hJump hGap hω₃ hδ.le hReserve hB hρ
  have hStable := eventually_deformedShift_central_area_stability_nonzero hδ hδ₄ hB
  let c := min (min c₁ c₂) (min c₃ c₄)
  refine ⟨C₁+1+1+C₄,by positivity,c,lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄),?_⟩
  filter_upwards [hSolved,hShell,hCentral,hPhase,hData,hStable] with n hSolved hShell hCentral hPhase hData hStable
  intro N M κ t q cutoff r R f χ η₀ u r₀ hr₀ hr₁ hη hWin hReg htLo htHi hDiag s hs H D μ W ψ
  let ε := N^(5*δ-1)
  let J := (Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*deformedShiftVarianceContourAreaPair f f χ D D
    (fun z v => deformedShiftT2ReferenceWick u t z v ψ)
  obtain ⟨hN₁,_,hFloor,_,_,_,hData⟩ := hData
  obtain ⟨_,_,_,hReg',hf,_,_,_,_,_,_,_,_,_,_⟩ := hData u r₀ P hr₀ hr₁ hP hReg htHi hDiag
  obtain ⟨hε,hεq,hqt,hth,hCentral⟩ := hCentral
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hR₁ : 1 ≤ R := Real.one_le_rpow hN₁ (zero_le_one.trans hP)
  have hεh : ε ≤ h := (hεq.trans hqt).trans hth
  have hfS : HasCompactSupport f := (hasCompactSupport_scaledShiftCutoff hR).mul_right
  have hStable' : ∀ p ∈ D, 1-deformedShiftExpectedSchurResponse u t
      ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ≠ 0 := by
    intro p hp
    change p.1 ∈ Icc (-(r₀/4)) (r₀/4) ∧ ε ≤ |p.2| ∧ |p.2| ≤ h at hp
    apply hStable u 0 r₀ η₀ t ε hr₀ hr₁ hη hWin hReg' htLo htHi hDiag hFloor p
    exact ⟨by simpa only [zero_sub,zero_add] using hp.1,hp.2⟩
  have hTriangle := norm_deformedShift_full_covariance_area_sub_reference_le
    u hDiag ht.le hf hfS hε hεh hR (hh₁.trans_le hR₁) hStable' s J
  have h₁ := hShell u r₀ hr₀ hr₁ hη hWin hReg htLo htHi hDiag s
  have h₂ := (hCentral u r₀ P hr₀ hr₁ hP hReg htHi hDiag s hs).1
  have h₃ := hPhase u r₀ P hr₀ hr₁ hP hReg htHi hDiag s hs
  have h₄ := hSolved u r₀ hr₀ hr₁ hη hWin hReg htLo htHi hDiag s hs
  have hBound : ‖(∫ p : ℝ×ℝ, helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2)-J‖ ≤
      C₁*N^(-c₁)+N^(-c₂)+N^(-c₃)+C₄*N^(-c₄) :=
    hTriangle.trans (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)
  have hp (d : ℝ) (hd : c ≤ d) : N^(-d) ≤ N^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hd)
  have hp₁ := mul_le_mul_of_nonneg_left (hp c₁ ((min_le_left _ _).trans (min_le_left _ _))) hC₁.le
  have hp₂ := hp c₂ ((min_le_left _ _).trans (min_le_right _ _))
  have hp₃ := hp c₃ ((min_le_right _ _).trans (min_le_left _ _))
  have hp₄ := mul_le_mul_of_nonneg_left (hp c₄ ((min_le_right _ _).trans (min_le_right _ _))) hC₄.le
  exact hBound.trans (calc
    _ ≤ C₁*N^(-c)+N^(-c)+N^(-c)+C₄*N^(-c) := add_le_add (add_le_add (add_le_add hp₁ hp₂) hp₃) hp₄
    _ = _ := by ring)

end LevyProbe
