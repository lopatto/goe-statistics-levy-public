module

public import Gaussian.DeformedShiftNativeLoopEvents
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual loop stability on the entire raised central area. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace LevyProbe

/-- The measured native stability estimate supplies nonvanishing of
the actual expected Schur factor on both signs of the central area. -/
theorem eventually_deformedShift_central_area_stability_nonzero
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let h := 1/(32*A^2)
      ∀ (u : UpperEntries n) (E₀ r η₀ t ε : ℝ),
        0 < r → r ≤ 1 → N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → N^δ*η₀ ≤ t → t ≤ N^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) → 2*N^(4*δ-1) ≤ ε →
        ∀ p ∈ Icc (E₀-r/4) (E₀+r/4) ×ˢ {y : ℝ | ε ≤ |y| ∧ |y| ≤ h},
          1-deformedShiftExpectedSchurResponse u t ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ≠ 0 := by
  let b : ℝ := min 1 ((1/A)/(A*(1+(4*A^2)^2)))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨_,_,_,_,hLoop⟩ := eventually_exists_deformedShift_native_loop_events hδ hδ₄ hA
  filter_upwards [hLoop] with n hn
  intro N h u E₀ r η₀ t ε hr hr₁ hη₀ hWin hReg ht₀ ht₁ hu hFloor p hp
  obtain ⟨_,hLoop⟩ := hn
  obtain ⟨_,_,_,_,hLoop⟩ := hLoop u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₀ ht₁ hu
  let z := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hRe : z.re = p.1 := by simp [z,Complex.mul_re]
  have hIm : z.im = p.2 := by simp [z,Complex.mul_im]
  have hH : h = 1/(16*A^2)/2 := by unfold h; ring
  have hzRe : z.re ∈ Icc (E₀-r/4) (E₀+r/4) := hRe.symm ▸ hp.1
  have hzLo : 2*N^(4*δ-1) ≤ |z.im| := by rw [hIm]; exact hFloor.trans hp.2.1
  have hzHi : |z.im| ≤ 1/(16*A^2)/2 := by rw [hIm,← hH]; exact hp.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hStab,_⟩ := hLoop z hzRe hzLo hzHi
  exact norm_pos_iff.mp ((half_pos hb).trans_le hStab)

end LevyProbe
