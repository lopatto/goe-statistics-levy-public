module

public import Gaussian.GOEFiniteKernelIdentity
public import Gaussian.GOETranslatedFactorialTest

/-! The quantitative even GOE translation estimate under the actual GOE law. -/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace LevyProbe

/-- `universalityperturbation2`: simultaneous translation within the central
oscillator strip changes the even GOE factorial test by the stated kernel bound
without any additional density hypothesis. -/
theorem exists_norm_evenGOE_factorialTest_translate_sub_le_unconditional
    {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {n : ℕ}, k ≤ n → Even n → ∀ {a b : ℝ}, a ≤ b →
      ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      (∀ v ∈ tsupport F, (∀ i j : Fin k, |v i - v j| ≤ L) ∧
        ∀ i t, t ∈ Icc a b → |goeHermiteMicroscopicScale n * (v i + t)| ≤ 1 / 2) →
      ‖factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - b)) -
        factorialTest (goe n) 0 (semicircleDensity 0) (fun v => F (fun i => v i - a))‖ ≤
        Real.sqrt (C * ((Real.sqrt n)⁻¹ + (b - a) / n)) * ∫ v, ‖F v‖ :=
  exists_norm_evenGOE_factorialTest_translate_sub_le evenGOEHermiteKernelIdentity hk hL

end LevyProbe
