module

public import Gaussian.LSYNativeShiftClosure

/-! The centered Gaussian-flow theorem from the deformed characteristic area estimate. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The complete auxiliary GOE argument, the original paired observation,
and the Fourier comparison reduce the centered Gaussian flow to the
deformed native characteristic area estimate. -/
theorem gaussianFlowAtZero_of_lsy_deformedNativeAreaRate
    (hArea : ∀ {d A : ℝ}, 0 < d → d < 1/8 → 1 < A → LSYDeformedNativeAreaRate A d (d/10)) :
    GaussianFlowAtZero := by
  apply gaussianFlowAtZero_of_lsy_native_deterministic_comparison
  intro δ hδ hδ₁
  let d := δ/8
  let ω₁ := d/10
  have hd : 0 < d := div_pos hδ (by norm_num)
  have hd₈ : d < 1/8 := by dsimp only [d]; linarith only [hδ₁]
  have hd₁ : d < 1 := hd₈.trans (by norm_num)
  have hω₁ : 0 < ω₁ := div_pos hd (by norm_num)
  have hSep : ω₁ < d/3 := by dsimp only [ω₁]; linarith only [hd]
  have hω₁d : ω₁ < d := by dsimp only [ω₁]; linarith only [hd]
  have hω₁q : ω₁ < 1/4 := hω₁d.trans (hd₈.trans (by norm_num))
  have hω₀ : d ≤ min 1 (2*d) := le_min hd₁.le (by linarith only [hd])
  refine ⟨d,ω₁,hd₁.le,by dsimp only [d]; linarith only [hδ],hω₁,hSep,hω₁d,hω₁q,fun A hA => ?_⟩
  refine lsyNativeDeterministicComparison_of_actual_shift_inputs hd hA hω₀ hω₁ hSep (hArea hd hd₈ hA) ?_
  intro D hD
  exact exists_eventually_lsy_auxiliaryGOE_actualEndpoint hd₁ hω₁ (by linarith only [hSep,hω₁]) hD

end LevyProbe
