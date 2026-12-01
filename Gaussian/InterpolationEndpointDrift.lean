module

public import Gaussian.InterpolationCenterRealComparison
public import Gaussian.InterpolationCenterZeroComparison
public import Gaussian.InterpolationCenterScale

/-! Both endpoint center comparisons on the same physical microscopic scale. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- A common endpoint particle trace compares the mixed center against the
native physical center at label one. At label zero its odd real trace gives
the comparison with the symmetric center. -/
theorem abs_interpolationEndpointDrift_le
    {T K B η : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 < η) (hSmall : K*T ≤ 1/2)
    {f₀ f₁ g : ℝ → ℝ}
    (hf₀ : ContinuousOn f₀ (Icc (0 : ℝ) T)) (hf₁ : ContinuousOn f₁ (Icc (0 : ℝ) T))
    (hg : ContinuousOn g (Icc (0 : ℝ) T)) (hInit₀ : f₀ 0 = 0) (hInit₁ : f₁ 0 = g 0)
    (m₀ m₁ : ℝ → ℂ → ℂ) (m mη : ℝ → ℝ → ℂ) (x₀ x₁ : ℝ → ℂ)
    (hDer : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt f₀ (-(m₀ t (f₀ t : ℂ)).re) t ∧
      HasDerivAt f₁ (-(m₁ t (f₁ t : ℂ)).re) t ∧ HasDerivAt g (-(m t (g t)).re) t)
    (hMix : ∀ t ∈ Ioo (0 : ℝ) T,
      ‖m₀ t (f₀ t : ℂ)-m₀ t ((η : ℂ)*Complex.I)‖ ≤ K*(η+|f₀ t|) ∧
      ‖m₁ t (f₁ t : ℂ)-m₁ t ((f₁ t : ℂ)+(η : ℂ)*Complex.I)‖ ≤ K*η)
    (hNative : ∀ t ∈ Ioo (0 : ℝ) T,
      ‖mη t (f₁ t)-m t (f₁ t)‖ ≤ K*η ∧
      ‖m t (f₁ t)-m t (g t)‖ ≤ K*|f₁ t-g t|)
    (hTrace : ∀ t ∈ Ioo (0 : ℝ) T,
      ‖m₀ t ((η : ℂ)*Complex.I)-x₀ t‖ ≤ B/η ∧ |(x₀ t).re| ≤ B/η ∧
      |(x₁ t).re-(m₁ t ((f₁ t : ℂ)+(η : ℂ)*Complex.I)).re| ≤ B/η ∧
      |(x₁ t).re-(mη t (f₁ t)).re| ≤ B/η) :
    ∀ t ∈ Icc (0 : ℝ) T, |f₀ t| ≤ 4*T*(B/η+K*η) ∧ |f₁ t-g t| ≤ 4*T*(B/η+K*η) := by
  have h₀ := abs_interpolationCenter_le_of_symmetric_trace hT hK hB hη hSmall hf₀ hInit₀
    (fun t => m₀ t (f₀ t : ℂ)) (fun t => m₀ t ((η : ℂ)*Complex.I)) x₀
    (fun t ht => (hDer t ht).1) (fun t ht => ⟨(hTrace t ht).1,(hTrace t ht).2.1⟩)
    (fun t ht => (hMix t ht).1)
  have h₁ := abs_centerPath_sub_le_of_common_real_trace hT hK hB hη hSmall hf₁ hg hInit₁
    (fun t => m₁ t (f₁ t : ℂ)) (fun t => m₁ t ((f₁ t : ℂ)+(η : ℂ)*Complex.I))
    (fun t => m t (f₁ t)) (fun t => mη t (f₁ t))
    (fun t => m t (g t)) x₁ (fun t ht => (hDer t ht).2)
    (fun t ht => ⟨(hMix t ht).2,(hNative t ht).1,(hTrace t ht).2.2.1,
      (hTrace t ht).2.2.2,(hNative t ht).2⟩)
  intro t ht
  refine ⟨(h₀ t ht).trans ?_,h₁ t ht⟩
  have hEq : 4*T*(B/η+K*η)-2*T*(2*B/η+K*η)=2*(T*K*η) := by ring
  linarith only [hEq,mul_nonneg (mul_nonneg hT hK) hη.le]

end LevyProbe
