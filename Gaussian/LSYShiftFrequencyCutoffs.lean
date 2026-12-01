module

public import Gaussian.ShiftFourierPhysicalTail
public import Gaussian.ShiftSmoothCutoff

/-! Nested smooth frequency cutoffs keep the inverse Gaussian loss within the power budget. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped ContDiff

namespace LevyProbe

private theorem tsupport_ofReal_scaledShiftCutoff_subset (r : ℝ) (hr : 0 < r) :
    tsupport (fun ξ => (scaledShiftCutoff r ξ:ℂ)) ⊆ Icc (-(2*r)) (2*r) := by
  have hSupport : Function.support (fun ξ => (scaledShiftCutoff r ξ:ℂ)) =
      Function.support (scaledShiftCutoff r) := by
    ext ξ
    simp only [Function.mem_support,ne_eq,Complex.ofReal_eq_zero]
  rw [tsupport, hSupport, ← tsupport]
  exact tsupport_scaledShiftCutoff_subset hr

/-- For any fixed upper logarithmic variance, choose a smaller band
inside a smooth inverse cutoff. Both cutoffs use the original low
frequency and doubled-radius construction. -/
theorem exists_lsy_shift_frequency_cutoffs {V η : ℝ} (hV : 0 ≤ V) (hη : 0 < η) :
    ∃ σ S : ℝ, 0 < σ ∧ 0 < S ∧
      ∃ (χ : ℝ → ℝ) (κ : ℝ → ℂ),
        Measurable χ ∧ ContDiff ℝ ∞ (fun ξ => (χ ξ:ℂ)) ∧
        HasCompactSupport (fun ξ => (χ ξ:ℂ)) ∧
        (∀ ξ, χ ξ ∈ Icc (0:ℝ) 1) ∧ (∀ ξ, |ξ| ≤ σ → χ ξ = 1) ∧
        tsupport (fun ξ => (χ ξ:ℂ)) ⊆ Icc (-(2*σ)) (2*σ) ∧
        ContDiff ℝ ∞ κ ∧ (∀ ξ, χ ξ = 0 ∨ κ ξ = 1) ∧
        tsupport κ ⊆ Icc (-S) S ∧ 2*Real.pi^2*V*S^2 < η := by
  let S := Real.sqrt (η/(4*Real.pi^2*(V+1)))
  let σ := S/4
  have hV₁ : 0 < V+1 := by positivity
  have hDen : 0 < 4*Real.pi^2*(V+1) := by positivity
  have hS : 0 < S := Real.sqrt_pos.mpr (div_pos hη hDen)
  have hσ : 0 < σ := div_pos hS (by norm_num)
  let χ := scaledShiftCutoff σ
  let κ (ξ : ℝ) := (scaledShiftCutoff (2*σ) ξ:ℂ)
  have hχ : ContDiff ℝ ∞ χ := contDiff_scaledShiftCutoff σ
  have hχC : ContDiff ℝ ∞ (fun ξ => (χ ξ:ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hχSupp := tsupport_ofReal_scaledShiftCutoff_subset σ hσ
  have hκC : ContDiff ℝ ∞ κ := Complex.ofRealCLM.contDiff.comp (contDiff_scaledShiftCutoff (2*σ))
  have hEq : 2*(2*σ) = S := by unfold σ; ring
  have hκSupp : tsupport κ ⊆ Icc (-S) S := by
    have h := tsupport_ofReal_scaledShiftCutoff_subset (2*σ) (by positivity)
    rwa [hEq] at h
  refine ⟨σ,S,hσ,hS,χ,κ,hχ.continuous.measurable,hχC,
    isCompact_Icc.of_isClosed_subset isClosed_closure hχSupp,
    scaledShiftCutoff_mem_Icc σ,fun ξ hξ => scaledShiftCutoff_eq_one hσ hξ,
    hχSupp,hκC,?_,hκSupp,?_⟩
  · intro ξ
    by_cases hξ : |ξ| ≤ 2*σ
    · right
      have h := scaledShiftCutoff_eq_one (show 0 < 2*σ by positivity) hξ
      change ((scaledShiftCutoff (2*σ) ξ:ℝ):ℂ) = 1
      rw [h,Complex.ofReal_one]
    · left
      apply Complex.ofReal_eq_zero.mp
      apply image_eq_zero_of_notMem_tsupport (f:=fun t => (χ t:ℂ))
      intro hs
      exact hξ (abs_le.mpr (hχSupp hs))
  · have hSq : S^2 = η/(4*Real.pi^2*(V+1)) := Real.sq_sqrt (div_nonneg hη.le hDen.le)
    rw [hSq]
    calc
      _ = (η/2)*(V/(V+1)) := by field_simp [Real.pi_ne_zero,hV₁.ne']; ring
      _ ≤ (η/2)*1 := mul_le_mul_of_nonneg_left ((div_le_one hV₁).mpr (by linarith)) (half_pos hη).le
      _ < _ := by rw [mul_one]; exact half_lt_self hη

end LevyProbe
