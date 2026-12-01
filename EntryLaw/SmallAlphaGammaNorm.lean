module

public import EntryLaw.SmallAlphaGammaLower
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! A priori norm bound for the weighted angular mean in Section 8. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `zgammazestimates`: a second-moment bound on the diagonal resolvent
bounds the norm of its expected weighted angular profile. -/
theorem norm_angularDiagonalMean_le_of_second_moment {β s ε : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) {n : ℕ}
    (P : Measure (UpperEntries n)) [IsProbabilityMeasure P] (j : Fin n) (E η : ℝ) (hη : 0 < η)
    (hMean : (∫ x, ‖diagonalResolvent x j E η‖^2 ∂P) ≤ ε⁻¹) :
    let Γ := Real.Gamma (1-β)
    let γ := Γ • ∫ x, cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη) ∂P
    ‖γ‖ ≤ Γ * max 1 (2*β) * ε^(-β/2) := by
  intro Γ γ
  let F (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)
  let A (x : UpperEntries n) := ‖diagonalResolvent x j E η‖
  have hΓ : 0 ≤ Γ := (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)).le
  have hK : 0 ≤ max 1 (2*β) := le_trans zero_le_one (le_max_left _ _)
  have hA (x : UpperEntries n) : 0 ≤ A x := norm_nonneg _
  have hCap (x : UpperEntries n) : A x ≤ η⁻¹ := by
    simpa only [A,one_div] using norm_diagonalResolvent_le_inv x j E η hη
  have hM : Measurable A := (continuous_resolventEntry j j E η hη.ne').norm.measurable
  have hB : Integrable (fun x => A x ^ 2) P := by
    refine (integrable_const ((η⁻¹)^2)).mono' (hM.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hA x) (hCap x) 2
  have hP : Integrable (fun x => (A x)^β) P := by
    refine (integrable_const ((η⁻¹)^β)).mono' ((measurable_rpow_const β).comp hM).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hA x) _)]
    exact Real.rpow_le_rpow (hA x) (hCap x) hβ.le
  have hβ₂ : 0 ≤ β/2 := (half_pos hβ).le
  have hRewrite (x : UpperEntries n) : (A x ^ 2) ^ (β/2) = (A x)^β := by
    rw [← Real.rpow_natCast_mul (hA x)]
    change (A x)^((2 : ℝ)*(β/2)) = (A x)^β
    rw [show (2 : ℝ)*(β/2) = β by ring]
  have hQ : Integrable ((fun a : ℝ => a^(β/2)) ∘ fun x => A x^2) P := by
    have hEq : ((fun a : ℝ => a^(β/2)) ∘ fun x => A x^2) = (fun x => (A x)^β) := funext hRewrite
    rw [hEq]
    exact hP
  have hJ := (Real.concaveOn_rpow hβ₂ (by linarith : β/2 ≤ 1)).le_map_integral
    (Real.continuous_rpow_const hβ₂).continuousOn isClosed_Ici
    (ae_of_all P fun x => sq_nonneg (A x)) hB hQ
  have hPower : (∫ x, (A x)^β ∂P) ≤ ε^(-β/2) := by
    simp only [hRewrite] at hJ
    rw [show -β/2 = -(β/2) by ring,Real.rpow_neg_eq_inv_rpow]
    exact hJ.trans (Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg (A x)) hMean hβ₂)
  have hPoint (x : UpperEntries n) : ‖F x‖ ≤ max 1 (2*β) * (A x)^β := by
    have h := norm_angularWeightedProfilePair_le hβ hβ₁ (r := 1-β+s) (by linarith) (by linarith)
      (rotatedDiagonalResolvent x j E η hη)
    simpa only [F,A,cavityAngularPower,rotatedDiagonalResolvent,Subtype.coe_mk,norm_mul,norm_neg,Complex.norm_I,one_mul]
      using h
  have hI : Integrable F P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E η hη
  change ‖Γ • (∫ x, F x ∂P)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg hΓ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hΓ
  calc
    _ ≤ ∫ x, ‖F x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ x, max 1 (2*β)*(A x)^β ∂P := integral_mono hI.norm (hP.const_mul _) hPoint
    _ = max 1 (2*β)*(∫ x, (A x)^β ∂P) := integral_const_mul _ _
    _ ≤ max 1 (2*β)*ε^(-β/2) := mul_le_mul_of_nonneg_left hPower hK

end LevyProbe
