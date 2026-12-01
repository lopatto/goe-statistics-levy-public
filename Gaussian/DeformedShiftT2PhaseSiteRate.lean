module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scalar reduction of the actual phase Taylor and reciprocal errors
at one outer spectral point of the T2 contour. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The actual fourth and eighth Schur moments and the measured
denominator event reduce the reciprocal error to one squared scale. -/
theorem deformedShift_T2_phaseReciprocalRoot_le
    {a L A c X₄ X₈ p : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hA : 0 < A) (hc : 0 ≤ c)
    (h₄ : X₄ ≤ c^4) (h₈ : X₈ ≤ c^8) (hp : p ≤ (a/L)^4) :
    Real.sqrt ((X₄/(L/2)^2+Real.sqrt X₈*Real.sqrt p/a^2)/A^4) ≤ 3*c^2/(L*A^2) := by
  have hP : Real.sqrt p ≤ (a/L)^2 := Real.sqrt_le_iff.2 ⟨sq_nonneg _,by rw [← pow_mul]; exact hp⟩
  have hX : Real.sqrt X₈ ≤ c^4 := Real.sqrt_le_iff.2 ⟨by positivity,by rw [← pow_mul]; exact h₈⟩
  have hT : Real.sqrt X₈*Real.sqrt p/a^2 ≤ c^4/L^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul hX hP (Real.sqrt_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
    field_simp [ha.ne',hL.ne']
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (c^4/(L/2)^2+c^4/L^2)/A^4 :=
      div_le_div_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right h₄ (by positivity)) hT) (by positivity)
    _ = 5*(c^4/(L*A)^2)/A^2 := by ring
    _ ≤ 9*(c^4/(L*A)^2)/A^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    _ = (3*c^2/(L*A^2))^2 := by ring

/-- The complete phase reciprocal and Taylor remainder splits into a
Ward-weighted site bound and a bare rare-event term. -/
theorem deformedShift_T2_phaseSite_error_le
    {a L A d s c J J₀ B X₄ X₈ p : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hA : 0 < A) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hp₀ : 0 ≤ p) (hJ : J ≤ J₀)
    (h₄ : X₄ ≤ c^4) (h₈ : X₈ ≤ c^8) (hp : p ≤ (a/L)^4) :
    s^2*((4*d/A^2+(2/a)*p)*J+(2/a)*B^2*p)+
      |s| *(2*Real.sqrt J*Real.sqrt ((X₄/(L/2)^2+Real.sqrt X₈*Real.sqrt p/a^2)/A^4)) ≤
    (4*s^2*d*J₀+6*|s| *Real.sqrt J₀*c^2/L)/A^2+s^2*(2/a)*p*(J₀+B^2) := by
  have hR := deformedShift_T2_phaseReciprocalRoot_le ha hL hA hc h₄ h₈ hp
  have hS : 0 ≤ 4*d/A^2+(2/a)*p := by positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hJ hS) le_rfl)
    (sq_nonneg s)) (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ) (by norm_num : (0:ℝ) ≤ 2)) hR
      (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _))).trans_eq ?_
  ring

end LevyProbe
