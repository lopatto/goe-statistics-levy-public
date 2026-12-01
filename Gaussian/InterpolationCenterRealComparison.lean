module

public import Gaussian.InterpolationCenterComparison

/-! Only the real part of the common trace enters the endpoint comparison. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Compare two physical centers using their common empirical real trace.
The microscopic regularization and spatial shift use full complex moduli. -/
theorem abs_centerPath_sub_le_of_common_real_trace
    {T K B η : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 < η)
    (hSmall : K*T ≤ 1/2) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) T)) (hg : ContinuousOn g (Icc (0 : ℝ) T)) (hInit : f 0 = g 0)
    (u uη v₀ vη v₁ empirical : ℝ → ℂ)
    (hDer : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt f (-(u t).re) t ∧ HasDerivAt g (-(v₁ t).re) t)
    (hLocal : ∀ t ∈ Ioo (0 : ℝ) T,
      ‖u t-uη t‖ ≤ K*η ∧ ‖vη t-v₀ t‖ ≤ K*η ∧
      |(empirical t).re-(uη t).re| ≤ B/η ∧ |(empirical t).re-(vη t).re| ≤ B/η ∧
      ‖v₀ t-v₁ t‖ ≤ K*|f t-g t|) :
    ∀ t ∈ Icc (0 : ℝ) T, |f t-g t| ≤ 4*T*(B/η+K*η) := by
  let r := fun (m : ℝ → ℂ) t => ((m t).re : ℂ)
  have hRe (z w : ℂ) : ‖(z.re : ℂ)-(w.re : ℂ)‖ ≤ ‖z-w‖ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  apply abs_centerPath_sub_le_of_common_trace hT hK hB hη hSmall hf hg hInit
    (r u) (r uη) (r v₀) (r vη) (r v₁) (r empirical)
  · simpa only [r,Complex.ofReal_re] using hDer
  · intro t ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hLocal t ht
    refine ⟨(hRe _ _).trans h₁,(hRe _ _).trans h₂,?_,?_,(hRe _ _).trans h₅⟩
    · simpa only [r,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h₃
    · simpa only [r,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h₄

end LevyProbe
