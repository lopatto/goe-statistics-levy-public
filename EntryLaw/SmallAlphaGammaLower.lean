module

public import EntryLaw.SmallAlphaAngularRank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The real-part lower bound on the expected angular profile in Section 8. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

private theorem cos_sector_pos {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    0 < Real.cos (Real.pi*β/2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [mul_pos Real.pi_pos hβ]
  · nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hβ₁)]

/-- The principal power on the right half-plane has the stated sector lower bound. -/
theorem re_cpow_real_ge_cos_mul_re_rpow {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {w : ℂ} (hw : 0 ≤ w.re) : Real.cos (Real.pi*β/2)*(w.re)^β ≤ (w^(β : ℂ)).re := by
  have hCos : 0 < Real.cos (Real.pi*β/2) := cos_sector_pos hβ hβ₁
  have hArg : |w.arg*β| ≤ Real.pi*β/2 := by
    rw [abs_mul,abs_of_pos hβ]
    have h := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi_div_two_iff.mpr hw) hβ.le
    exact h.trans_eq (by ring)
  have hBetaPi : Real.pi*β/2 ≤ Real.pi := by
    nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr hβ₁)]
  have hC : Real.cos (Real.pi*β/2) ≤ Real.cos (w.arg*β) := by
    rw [← Real.cos_abs (w.arg*β)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hBetaPi hArg
  rw [Complex.cpow_ofReal_re]
  calc
    _ ≤ Real.cos (Real.pi*β/2)*‖w‖^β :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw (Complex.re_le_norm _) hβ.le) hCos.le
    _ ≤ Real.cos (w.arg*β)*‖w‖^β := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

/-- `gammazlower`: the expected profile has a real-part lower bound set by the
assumed fractional diagonal moment, uniformly over the whole first-quadrant arc. -/
theorem angularDiagonalMean_re_lower_on_segment {β s ε : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 < s) (hε : 0 < ε) {n : ℕ}
    (P : Measure (UpperEntries n)) [IsProbabilityMeasure P] (j : Fin n) (E η : ℝ) (hη : 0 < η)
    (hMean : ε ≤ ∫ x, ((diagonalResolvent x j E η).im)^β ∂P) (a : AngularSegment) :
    let Γ := Real.Gamma (1-β)
    let γ := Γ • ∫ x, cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη) ∂P
    0 < Γ*Real.cos (Real.pi*β/2)*ε ∧
      Γ*Real.cos (Real.pi*β/2)*ε ≤ (γ.1 a).re := by
  intro Γ γ
  let F (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)
  let c := Real.cos (Real.pi*β/2)
  let L : AngularProfilePair →L[ℝ] ℝ := (Complex.reCLM).comp ((angularProfileValueEval a).restrictScalars ℝ)
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have hc : 0 < c := cos_sector_pos hβ hβ₁
  have hFI : Integrable F P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E η hη
  have hLI : Integrable (fun x => L (F x)) P := L.integrable_comp hFI
  have hD : Integrable (fun x => ((diagonalResolvent x j E η).im)^β) P := by
    have hM : Measurable (fun x : UpperEntries n => ((diagonalResolvent x j E η).im)^β) :=
      (measurable_rpow_const β).comp (Complex.continuous_im.measurable.comp
        (continuous_resolventEntry j j E η hη.ne').measurable)
    refine (integrable_const (η^(-β))).mono' hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have him : 0 ≤ (diagonalResolvent x j E η).im := (diagonalResolvent_im_pos x j E η hη).le
    have hCap : (diagonalResolvent x j E η).im ≤ η⁻¹ :=
      (Complex.im_le_norm _).trans (by simpa only [one_div] using norm_diagonalResolvent_le_inv x j E η hη)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg him _),Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow him hCap hβ.le
  have hLower (x : UpperEntries n) : c*((diagonalResolvent x j E η).im)^β ≤ L (F x) := by
    let z := rotatedDiagonalResolvent x j E η hη
    let w := angularPairing (z : ℂ) (normalizedAngularDirection (a : ℝ))
    have hRe : w.re = (diagonalResolvent x j E η).im := by
      rw [show w.re = (z : ℂ).re from re_angularPairing_normalizedAngularDirection _ _]
      simp [z,rotatedDiagonalResolvent,Complex.mul_re]
    have hw : 0 ≤ w.re := hRe.symm ▸ (diagonalResolvent_im_pos x j E η hη).le
    change c*((diagonalResolvent x j E η).im)^β ≤ (w^(β : ℂ)).re
    rw [← hRe]
    exact re_cpow_real_ge_cos_mul_re_rpow hβ hβ₁ hw
  have hL : Γ*c*ε ≤ L γ := by
    change Γ*c*ε ≤ L (Γ • (∫ x, F x ∂P))
    rw [L.map_smul,smul_eq_mul,← L.integral_comp_comm hFI]
    have h := integral_mono (hD.const_mul c) hLI hLower
    rw [integral_const_mul] at h
    have h' := mul_le_mul_of_nonneg_left h hΓ.le
    have h'' := mul_le_mul_of_nonneg_left hMean (mul_nonneg hΓ.le hc.le)
    linarith only [h',h'',show Γ*(c*∫ x, ((diagonalResolvent x j E η).im)^β ∂P) =
      Γ*c*(∫ x, ((diagonalResolvent x j E η).im)^β ∂P) by ring]
  exact ⟨mul_pos (mul_pos hΓ hc) hε,hL⟩

/-- `gammazlower` on the original first-quadrant unit arc. -/
theorem angularDiagonalMean_re_lower_on_arc {β s ε : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 < s) (hε : 0 < ε) {n : ℕ}
    (P : Measure (UpperEntries n)) [IsProbabilityMeasure P] (j : Fin n) (E η : ℝ) (hη : 0 < η)
    (hMean : ε ≤ ∫ x, ((diagonalResolvent x j E η).im)^β ∂P) (u : AngularUnitArc) :
    let Γ := Real.Gamma (1-β)
    let γ := Γ • ∫ x, cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη) ∂P
    0 < Γ*Real.cos (Real.pi*β/2)*ε ∧
      Γ*Real.cos (Real.pi*β/2)*ε ≤ (angularArcProfileComponents β (1-β+s) γ u).1.re := by
  intro Γ γ
  let a := angularArcToSegment u
  have ⟨hPos,hL⟩ := angularDiagonalMean_re_lower_on_segment hβ hβ₁ hs hε P j E η hη hMean a
  refine ⟨hPos,?_⟩
  have hscale : 1 ≤ (angularArcScale (u : ℂ))^β :=
    Real.one_le_rpow (angularArcScale_bounds u).1 hβ.le
  have hVal : 0 ≤ (γ.1 a).re := hPos.le.trans hL
  change Γ*Real.cos (Real.pi*β/2)*ε ≤ (((((angularArcScale (u : ℂ))^β : ℝ) : ℂ) * (γ.1 a))).re
  rw [Complex.re_ofReal_mul]
  exact hL.trans (le_mul_of_one_le_left hVal hscale)

end LevyProbe
