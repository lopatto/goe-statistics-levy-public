module

public import Gaussian.ShortRangeExpWeightBounds
public import Gaussian.ShortRangeSmoothCutoff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-! A bounded smooth position energy that agrees locally with one plus the square. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The bounded square cutoff is dominated by one plus the square everywhere.
Its first two derivatives are exact on the position-safe interval. -/
theorem exists_shortRange_quadraticCutoff {R : ℝ} (hR : 0 < R) (M₀ : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 3 g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1+x^2) ∧
      (∀ x, |x| ≤ R → g x = 1+x^2 ∧ deriv g x = 2*x ∧ deriv (deriv g) x = 2) ∧
      ∃ M, 1 ≤ M ∧ M₀ ≤ M ∧
        (∀ x, |g x| ≤ M) ∧ (∀ x, |deriv g x| ≤ M) ∧
        (∀ x, |deriv (deriv g) x| ≤ M) ∧ (∀ x, |iteratedDeriv 3 g x| ≤ M) := by
  obtain ⟨C,hC,hCut⟩ := exists_shortRange_smoothCutoff
  have h₂ : 0 ≤ 2*R := by positivity
  obtain ⟨ψ,hψ,hOdd,hId,hRight,hDer,_⟩ := hCut h₂ (show 0 < (1:ℝ) by norm_num)
  let p : ℝ := 2*R+1/2
  let g (x : ℝ) : ℝ := 1+(ψ x)^2
  let q (x : ℝ) : ℝ := 1+x^2
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (hψ.pow 2)
  have hRight' (x : ℝ) (hx : 2*R+1 ≤ x) : g x = 1+p^2 := by simp only [g,hRight x hx,neg_sq,p]
  have hLeft' (x : ℝ) (hx : x ≤ -(2*R+1)) : g x = 1+p^2 := by
    have he := hRight' (-x) (by linarith)
    simpa only [g,hOdd,neg_sq] using he
  obtain ⟨hg3,hBounds⟩ := exists_shortRange_taylor_bound hg hLeft' hRight' M₀
  refine ⟨g,hg3,?_,?_,hBounds⟩
  · intro x
    refine ⟨by dsimp only [g]; positivity,?_⟩
    have hψB (s : ℝ) : |deriv ψ s| ≤ 1 := by
      rw [abs_of_nonpos (neg_nonneg.mp (hDer s).1)]
      exact (hDer s).2
    have hz : ψ 0 = 0 := by simpa only [neg_zero] using hId 0 (by simpa only [abs_zero] using h₂)
    have hAbs : |ψ x| ≤ |x| := by
      simpa only [hz,sub_zero,one_mul] using
        abs_shortRange_weight_sub_le (hψ.differentiable (by simp)) hψB x 0
    unfold g
    exact add_le_add le_rfl (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2)
  · intro x hx
    have hQ (y : ℝ) : HasDerivAt q (2*y) y := by
      convert (hasDerivAt_const y (1:ℝ)).add ((hasDerivAt_id y).pow 2) using 1
      · funext z
        simp only [q,Pi.add_apply,Pi.pow_apply,id_eq]
      · norm_num
    have hQ' : deriv q = fun y => 2*y := funext fun y => (hQ y).deriv
    have hQ2 : deriv (deriv q) x = 2 := by
      rw [hQ']
      simpa only [id_eq,mul_one] using ((hasDerivAt_id x).const_mul (2:ℝ)).deriv
    have hEq : g =ᶠ[𝓝 x] q := by
      have hOpen : IsOpen {y : ℝ | |y| < 2*R} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hOpen.mem_nhds (show |x| < 2*R by linarith)] with y hy
      simp only [g,q,hId y (show |y| < 2*R from hy).le,neg_sq]
    exact ⟨hEq.eq_of_nhds,hEq.deriv_eq.trans (hQ x).deriv,hEq.deriv.deriv_eq.trans hQ2⟩

end LevyProbe
