module

public import Gaussian.DeformedShiftT2SiteDeletionResidual

/-! The actual inner T2 errors have the three inverse-height envelopes
used for the almost-analytic contour integration. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- Expanding the actual T2 moment scales gives the one differentiated
response term and the two parts of the quadratic reciprocal term. -/
theorem deformedShift_T2_deletionRate_le
    {N a t L α β F I C₀ C₁ C₂ C₃ : ℝ}
    (hN : 0 < N) (ha : 0 < a) (ht : 0 ≤ t) (hL : 0 < L)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hF : 0 ≤ F) (hI : 0 ≤ I)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (ha₀ : α ≤ C₀*L/Real.sqrt (N*a))
    (hb₀ : β ≤ C₁*t/Real.sqrt (N*a^3))
    (hI₀ : I ≤ C₂+C₃*t/Real.sqrt (N*a^3)) :
    N*F/L^2*(α*β+8*α^2*I/L) ≤ F*(
      C₀*C₁*t/(L*a^2)+8*C₀^2*C₂/(L*a)+
      8*C₀^2*C₃*t/(L*a*Real.sqrt (N*a^3))) := by
  let B := Real.sqrt (N*a)
  let D := Real.sqrt (N*a^3)
  have hB : 0 < B := Real.sqrt_pos.2 (mul_pos hN ha)
  have hD : 0 < D := Real.sqrt_pos.2 (mul_pos hN (pow_pos ha _))
  have hBsq : B^2 = N*a := Real.sq_sqrt (by positivity)
  have hBD : B*D = N*a^2 := by
    unfold B D
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (N*a)*(N*a^3) = (N*a^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hU := mul_le_mul ha₀ hb₀ hβ (by positivity)
  have hV := mul_le_mul (pow_le_pow_left₀ hα ha₀ 2) hI₀ hI (by positivity)
  have hV₀ : 8*α^2*I/L ≤ 8*((C₀*L/B)^2*(C₂+C₃*t/D))/L := by
    simpa only [mul_assoc] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV (by norm_num : 0 ≤ (8:ℝ))) hL.le
  refine (mul_le_mul_of_nonneg_left (add_le_add hU hV₀) (by positivity : 0 ≤ N*F/L^2)).trans_eq ?_
  change N*F/L^2*((C₀*L/B)*(C₁*t/D)+8*((C₀*L/B)^2*(C₂+C₃*t/D))/L) = _
  have hU' : N*F/L^2*((C₀*L/B)*(C₁*t/D)) = F*(C₀*C₁*t/(L*a^2)) := by
    calc
      _ = N*F/L^2*((C₀*C₁*L*t)/(B*D)) := by ring
      _ = _ := by rw [hBD]; field_simp [hN.ne',ha.ne',hL.ne'] <;> ring
  have hV' : N*F/L^2*(8*((C₀*L/B)^2*(C₂+C₃*t/D))/L) =
      F*(8*C₀^2*C₂/(L*a)+8*C₀^2*C₃*t/(L*a*D)) := by
    rw [div_pow,hBsq]
    field_simp [hN.ne',ha.ne',hL.ne',hD.ne']
  rw [mul_add,hU',hV']
  change F*(C₀*C₁*t/(L*a^2))+F*(8*C₀^2*C₂/(L*a)+8*C₀^2*C₃*t/(L*a*D)) =
    F*(C₀*C₁*t/(L*a^2)+8*C₀^2*C₂/(L*a)+8*C₀^2*C₃*t/(L*a*D))
  ring

end LevyProbe
