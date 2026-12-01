module

public import EntryLaw.SmallAlphaAngularRank
public import Local.BulkSpectralVariation

/-! The diagonal moments propagate between neighboring near-zero mesh points. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- The Section 7 diagonal second moment under the fixed removed-entry law. -/
def smallDiagonalSecondMoment {n : ℕ} (P : Measure (UpperEntries n)) (j : Fin n) (E η : ℝ) : ℝ :=
  ∫ x, ‖diagonalResolvent x j E η‖^2 ∂P

/-- The Section 7 mean angular moment in the normalized weighted graph. -/
def smallAngularMean {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s)
    {n : ℕ} (P : Measure (UpperEntries n)) (j : Fin n) (E η : ℝ) (hη : 0 < η) : AngularProfilePair :=
  Real.Gamma (1-β) • ∫ x, cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη) ∂P

private theorem integrable_squaredDiagonalNorm {n : ℕ} (P : Measure (UpperEntries n)) [IsFiniteMeasure P]
    (j : Fin n) (E η : ℝ) (hη : 0 < η) : Integrable (fun x => ‖diagonalResolvent x j E η‖^2) P := by
  refine (integrable_const (η⁻¹^2 : ℝ)).mono' ?_ (ae_of_all P fun x => ?_)
  · exact ((continuous_resolventEntry j j E η hη.ne').norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖diagonalResolvent x j E η‖ ≤ η⁻¹ := by
      simpa only [one_div] using (norm_diagonalResolvent_le_inv x j E η hη)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- `localsmallalpha`: the change of the second moment is controlled by the
resolvent identity and the reciprocal of the common lower height. -/
theorem abs_smallDiagonalSecondMoment_sub_le {n : ℕ} (P : Measure (UpperEntries n))
    [IsProbabilityMeasure P] (j : Fin n) (E E' η η' : ℝ) {low d : ℝ}
    (hlow : 0 < low) (hη : low ≤ η) (hη' : low ≤ η')
    (hd : ‖((E:ℂ)+Complex.I*(η:ℂ))-((E':ℂ)+Complex.I*(η':ℂ))‖/(η*η') ≤ d) :
    |smallDiagonalSecondMoment P j E η-smallDiagonalSecondMoment P j E' η'| ≤ 2*low⁻¹*d := by
  have hη₀ := hlow.trans_le hη
  have hη₀' := hlow.trans_le hη'
  unfold smallDiagonalSecondMoment
  rw [← integral_sub (integrable_squaredDiagonalNorm P j E η hη₀)
    (integrable_squaredDiagonalNorm P j E' η' hη₀'), ← Real.norm_eq_abs]
  have hb : ∀ x : UpperEntries n, ‖‖diagonalResolvent x j E η‖^2-‖diagonalResolvent x j E' η'‖^2‖
      ≤ 2*low⁻¹*d := by
    intro x
    let r := ‖diagonalResolvent x j E η‖
    let r' := ‖diagonalResolvent x j E' η'‖
    have hr (e h : ℝ) (hh : low ≤ h) : ‖diagonalResolvent x j e h‖ ≤ low⁻¹ := by
      have hp := hlow.trans_le hh
      exact (by simpa only [one_div] using norm_diagonalResolvent_le_inv x j e h hp :
        ‖diagonalResolvent x j e h‖ ≤ h⁻¹).trans (inv_anti₀ hlow hh)
    have hDiff := (abs_norm_sub_norm_le (diagonalResolvent x j E η) (diagonalResolvent x j E' η')).trans
      ((norm_diagonalResolvent_sub_spectral_le x j E E' η η' hη₀ hη₀').trans hd)
    change ‖r^2-r'^2‖ ≤ _
    rw [Real.norm_eq_abs, show r^2-r'^2 = (r+r')*(r-r') by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith only [hr E η hη,hr E' η' hη']) hDiff (abs_nonneg _)
      (by positivity)
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all P hb)

/-- `localsmallalpha`: the weighted mean changes by the same coefficient Hölder
bound as a single diagonal entry, uniformly in the matrix size and law. -/
theorem norm_smallAngularMean_sub_le {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hs : 0 < s) (hsβ : s < β) {n : ℕ} (P : Measure (UpperEntries n)) [IsProbabilityMeasure P]
    (j : Fin n) (E E' η η' : ℝ) {low d : ℝ} (hlow : 0 < low) (hη : low ≤ η) (hη' : low ≤ η')
    (hd : ‖((E:ℂ)+Complex.I*(η:ℂ))-((E':ℂ)+Complex.I*(η':ℂ))‖/(η*η') ≤ d) :
    ‖smallAngularMean hβ hβ₁ hs P j E η (hlow.trans_le hη)-
        smallAngularMean hβ hβ₁ hs P j E' η' (hlow.trans_le hη')‖ ≤
      Real.Gamma (1-β)*(4*d^β + 8*β*(low⁻¹)^(β-s)*d^s) := by
  let F (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η (hlow.trans_le hη))
  let G (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E' η' (hlow.trans_le hη'))
  have hF : Integrable F P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E η _
  have hG : Integrable G P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E' η' _
  have hGamma : 0 ≤ Real.Gamma (1-β) := (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)).le
  change ‖Real.Gamma (1-β) • (∫ x, F x ∂P) - Real.Gamma (1-β) • (∫ x, G x ∂P)‖ ≤ _
  have hSmul : Real.Gamma (1-β) • ((∫ x, F x ∂P)-(∫ x, G x ∂P)) =
      Real.Gamma (1-β) • (∫ x, F x ∂P)-Real.Gamma (1-β) • (∫ x, G x ∂P) :=
    smul_sub _ _ _
  rw [← hSmul,norm_smul,Real.norm_of_nonneg hGamma,← integral_sub hF hG]
  apply mul_le_mul_of_nonneg_left _ hGamma
  have hb : ∀ x : UpperEntries n, ‖F x-G x‖ ≤ 4*d^β+8*β*(low⁻¹)^(β-s)*d^s := by
    intro x
    let a := rotatedDiagonalResolvent x j E η (hlow.trans_le hη)
    let b := rotatedDiagonalResolvent x j E' η' (hlow.trans_le hη')
    have ha₀ := norm_angularWeightedProfilePair_sub_le hβ hβ₁ hs hsβ a b
    have hD : ‖(a:ℂ)-(b:ℂ)‖ ≤ d := by
      change ‖-Complex.I*diagonalResolvent x j E η- -Complex.I*diagonalResolvent x j E' η'‖ ≤ d
      rw [← mul_sub,norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact (norm_diagonalResolvent_sub_spectral_le x j E E' η η' (hlow.trans_le hη)
        (hlow.trans_le hη')).trans hd
    have hCap (e h : ℝ) (hh : low ≤ h) : ‖(rotatedDiagonalResolvent x j e h (hlow.trans_le hh):ℂ)‖ ≤ low⁻¹ := by
      rw [norm_rotatedDiagonalResolvent]
      exact (by simpa only [one_div] using norm_diagonalResolvent_le_inv x j e h (hlow.trans_le hh) :
        ‖diagonalResolvent x j e h‖ ≤ h⁻¹).trans (inv_anti₀ hlow hh)
    have hm : max ‖(a:ℂ)‖ ‖(b:ℂ)‖ ≤ low⁻¹ := max_le (hCap E η hη) (hCap E' η' hη')
    refine ha₀.trans (add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hD hβ.le) (by norm_num)) ?_)
    have hMp := Real.rpow_le_rpow ((norm_nonneg (a:ℂ)).trans (le_max_left _ _)) hm (sub_nonneg.mpr hsβ.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hMp (by positivity))
      (Real.rpow_le_rpow (norm_nonneg _) hD hs.le) (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all P hb)

end LevyProbe
