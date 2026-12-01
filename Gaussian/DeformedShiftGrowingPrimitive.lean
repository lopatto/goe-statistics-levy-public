module

public import Gaussian.DeformedShiftOuterCutoff
public import Gaussian.TruncatedCauchyCompactPrimitive

/-! The compact shift test has uniform mesoscopic bounds when its outer
cutoff grows past the original polynomial spectral range. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace LevyProbe

/-- The normalized heat primitive with a growing outer radius has first and
second derivative L¹ norms of order `1` and `1/t`, respectively. -/
theorem exists_compactCutoffShiftPrimitive_growing_label_norm_bounds
    {density : ℝ≥0} (hDensity : 0 < density) :
    ∃ B > 0, ∀ (time cutoff : ℝ≥0) (r R : ℝ), 0 < time → time ≤ 1 → time ≤ cutoff →
      (time : ℝ) ≤ r → 1 ≤ R →
      let p := truncatedCauchyLabelDensity time density cutoff
      let f := compactCutoffShiftPrimitive (scaledShiftCutoff R) (scaledShiftCutoff r) p
      (∫ x, |f x|) ≤ B*R ∧ (∫ x, |deriv f x|) ≤ B ∧
        (∫ x, |deriv (deriv f) x|) ≤ B/(time : ℝ) ∧
        ∀ S : Set ℝ, MeasurableSet S → (∀ x ∈ S, 2*r < |x|) →
          (∫ x in S, |deriv (deriv f) x|) ≤ B/R := by
  obtain ⟨C,hC,hCbound⟩ := exists_deriv_scaledShiftCutoff_le
  obtain ⟨P,hP,hPbound⟩ := exists_truncatedCauchyLabelDensity_deriv_L1_sup hDensity
  let L₀ := ∫ x, |unitShiftBump x|
  let L₁ := ∫ x, |deriv unitShiftBump x|
  let L₂ := ∫ x, |deriv (deriv unitShiftBump) x|
  have hL₀ : 0 ≤ L₀ := integral_nonneg fun _ => abs_nonneg _
  have hL₁ : 0 ≤ L₁ := integral_nonneg fun _ => abs_nonneg _
  have hL₂ : 0 ≤ L₂ := integral_nonneg fun _ => abs_nonneg _
  let B := L₀+L₁+1+L₂+3*C+Real.pi*P
  refine ⟨B,by unfold B; positivity,?_⟩
  intro time cutoff r R ht ht₁ htc htr hR p f
  let t : ℝ := time
  let θ := scaledShiftCutoff R
  let χ := scaledShiftCutoff r
  have ht' : 0 < t := ht
  have ht₁' : t ≤ 1 := ht₁
  have hr := ht'.trans_le htr
  have hR' := zero_lt_one.trans_le hR
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have htc' := ht.trans_le htc
  obtain ⟨hp₀,hp,hMass⟩ := truncatedCauchyLabelDensity_mass ht hDensity htc'
  have hps : ContDiff ℝ ∞ p := contDiff_truncatedCauchyLabelDensity ht hDensity htc'
  obtain ⟨hpI,hpL, _⟩ := hPbound time cutoff ht htc
  obtain ⟨h₀,h₁,h₂⟩ :=
    integral_abs_compactCutoffShiftPrimitive_derivs_le
      (contDiff_scaledShiftCutoff R) (contDiff_scaledShiftCutoff r) hps
      (hasCompactSupport_scaledShiftCutoff hR') (scaledShiftCutoff_mem_Icc R)
      (scaledShiftCutoff_mem_Icc r) hp hp₀ hMass hpI (hCbound R hR') (hCbound r hr)
  obtain ⟨hθ₀,hθ₁,hθ₂⟩ := integral_abs_derivs_scaledShiftCutoff hR'
  have hL₀B : L₀ ≤ B := by unfold B; linarith only [hL₁,hL₂,hC,mul_nonneg Real.pi_pos.le hP.le]
  have hL₁B : L₁+1 ≤ B := by unfold B; linarith only [hL₀,hL₂,hC,mul_nonneg Real.pi_pos.le hP.le]
  have hL₂B : L₂+3*C+Real.pi*P ≤ B := by unfold B; linarith only [hL₀,hL₁]
  refine ⟨h₀.trans (hθ₀.trans_le ((mul_le_mul_of_nonneg_left hL₀B hR'.le).trans_eq (mul_comm R B))),
    h₁.trans ((by rw [hθ₁] : (∫ x, |deriv θ x|)+1 = L₁+1).trans_le hL₁B),?_,?_⟩
  · have hθ₂' : (∫ x, |deriv (deriv θ) x|) ≤ L₂ :=
      hθ₂.trans_le ((mul_le_mul_of_nonneg_right hRinv hL₂).trans_eq (one_mul _))
    have hOR : C/R ≤ C := div_le_self hC.le hR
    have hIR : C/r ≤ C/t := div_le_div_of_nonneg_left hC.le ht' htr
    have hL : L₂+2*C ≤ (L₂+2*C)/t := (le_div_iff₀ ht').2
      (mul_le_of_le_one_right (by positivity) ht₁')
    calc
      _ ≤ L₂+(2*C+C/t)+Real.pi*P/t :=
        h₂.trans (add_le_add (add_le_add hθ₂' (add_le_add
          (mul_le_mul_of_nonneg_left hOR (by norm_num)) hIR)) hpL)
      _ = (L₂+2*C)+C/t+Real.pi*P/t := by ring
      _ ≤ (L₂+2*C)/t+C/t+Real.pi*P/t := add_le_add (add_le_add hL le_rfl) le_rfl
      _ = (L₂+3*C+Real.pi*P)/t := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hL₂B ht'.le
  · intro S hS hFar
    refine (integral_abs_compactCutoffShiftPrimitive_secondDerivative_far_le
      (contDiff_scaledShiftCutoff r) hps (scaledShiftCutoff_mem_Icc r) hp hp₀ hMass hR' hS ?_).trans ?_
    · intro x hx
      have hχx := eventuallyEq_zero_scaledShiftCutoff hr (hFar x hx)
      exact ⟨hχx.eq_of_nhds, hχx.deriv_eq.trans (deriv_const x 0)⟩
    · rw [← div_eq_inv_mul]
      have hL₂only : L₂ ≤ B := by
        unfold B
        linarith only [hL₀,hL₁,hC,mul_nonneg Real.pi_pos.le hP.le]
      exact div_le_div_of_nonneg_right hL₂only hR'.le

end LevyProbe
