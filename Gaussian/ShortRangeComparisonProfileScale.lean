module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The point-source profile scale after collapse of the early finite kernel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The clipped first moment and the two cutoff-density variations
are all on the scale ( (s₁/t₁)/(N t₁) ). The growth factor includes
the Cauchy envelope coefficient and the clipped logarithm. -/
theorem shortRangeComparison_profile_error_from_scale
    {N s₁ t₁ growth K mesh BF shape width γFloor spaceConstant timeConstant rigidity timeDifference : ℝ}
    (hN : 0 < N) (h₁ : 0 < s₁) (ht : 0 < t₁) (hK : 1 ≤ K) (hG : 1 ≤ growth)
    (hBF₀ : 0 ≤ BF) (hShape₀ : 0 ≤ shape)
    (hWidth : 0 ≤ width) (hFloor : 0 < γFloor)
    (hSpace₀ : 0 ≤ spaceConstant) (hTime₀ : 0 ≤ timeConstant) (hRigidity₀ : 0 ≤ rigidity)
    (hDifference₀ : 0 ≤ timeDifference)
    (hMesh : mesh ≤ K/N) (hBF : BF ≤ K/t₁) (hShape : shape ≤ K*growth)
    (hWidthScale : width/γFloor ≤ K*(s₁/t₁))
    (hSpace : spaceConstant ≤ K/t₁^2) (hTime : timeConstant ≤ K/t₁^2)
    (hRigidity : rigidity ≤ K*growth*s₁) (hDifference : timeDifference ≤ s₁) :
    mesh*(16*BF*shape*(width/γFloor)+spaceConstant*rigidity+timeConstant*timeDifference) ≤
      (16*K^4+K^3+K^2)*growth*(s₁/t₁)/(N*t₁) := by
  have hK₀ := zero_le_one.trans hK
  have hG₀ := zero_le_one.trans hG
  have hMain : 16*BF*shape*(width/γFloor) ≤ (16*K^3)*growth*s₁/t₁^2 := by
    calc
      _ ≤ (16*(K/t₁)*(K*growth))*(K*(s₁/t₁)) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hBF (by norm_num)) hShape
          hShape₀ (by positivity)) hWidthScale (by positivity) (by positivity)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have hRigid : spaceConstant*rigidity ≤ K^2*growth*s₁/t₁^2 := by
    refine (mul_le_mul hSpace hRigidity hRigidity₀ (by positivity)).trans_eq ?_
    ring
  have hLength : timeConstant*timeDifference ≤ K*growth*s₁/t₁^2 := by
    calc
      _ ≤ (K/t₁^2)*s₁ := mul_le_mul hTime hDifference hDifference₀ (by positivity)
      _ ≤ (K/t₁^2)*(growth*s₁) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left h₁.le hG) (by positivity)
      _ = _ := by ring
  have hSum := add_le_add (add_le_add hMain hRigid) hLength
  refine (mul_le_mul hMesh hSum (by positivity) (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

end LevyProbe
