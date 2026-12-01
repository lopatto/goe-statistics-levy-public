module

public import Gaussian.ShortRangeWeightBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! Uniform Taylor bounds for the smooth exponential cutoff weight. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

/-- A smooth weight with two constant plateaus has one bound for its value
and its first three derivatives. The bound can dominate an independent cap. -/
theorem exists_shortRange_taylor_bound {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {a b l r : ℝ} (hLeft : ∀ x ≤ a, g x = l) (hRight : ∀ x ≥ b, g x = r) (M₀ : ℝ) :
    ContDiff ℝ 3 g ∧ ∃ M, 1 ≤ M ∧ M₀ ≤ M ∧
      (∀ x, |g x| ≤ M) ∧ (∀ x, |deriv g x| ≤ M) ∧
      (∀ x, |deriv (deriv g) x| ≤ M) ∧ (∀ x, |iteratedDeriv 3 g x| ≤ M) := by
  have hDb (n : ℕ) : ∃ C ≥ 0, ∀ x, |iteratedDeriv n g x| ≤ C :=
    exists_bound_iteratedDeriv_of_twoPlateaus n (hg.of_le (by simp)) hLeft hRight
  obtain ⟨C0,hC0,hD0⟩ := hDb 0
  obtain ⟨C1,hC1,hD1⟩ := hDb 1
  obtain ⟨C2,hC2,hD2⟩ := hDb 2
  obtain ⟨C3,hC3,hD3⟩ := hDb 3
  let M := max 1 M₀+C0+C1+C2+C3
  have hm1 : 1 ≤ max 1 M₀ := le_max_left ..
  have hm0 : M₀ ≤ max 1 M₀ := le_max_right ..
  refine ⟨hg.of_le (by simp),M,by dsimp [M]; linarith,by dsimp [M]; linarith,?_,?_,?_,?_⟩
  · intro x
    exact (by simpa only [iteratedDeriv_zero] using hD0 x : |g x| ≤ C0).trans
      (by dsimp [M]; linarith)
  · intro x
    exact (by simpa only [iteratedDeriv_one] using hD1 x : |deriv g x| ≤ C1).trans
      (by dsimp [M]; linarith)
  · intro x
    have he : iteratedDeriv 2 g = deriv (deriv g) := by
      rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
    exact (by simpa only [he] using hD2 x : |deriv (deriv g) x| ≤ C2).trans
      (by dsimp [M]; linarith)
  · exact fun x => (hD3 x).trans (by dsimp [M]; linarith)

/-- The exponential of a smooth two-plateau cutoff has the four retained
Taylor quantities bounded by a single constant, increased to dominate any
independent drift or amplitude cap. -/
theorem exists_shortRange_expWeight_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b l r : ℝ} (hL : ∀ x ≤ a, ψ x = l) (hR : ∀ x ≥ b, ψ x = r) (ν M₀ : ℝ) :
    let g := fun x => Real.exp (ν * ψ x)
    ContDiff ℝ 3 g ∧ ∃ M, 1 ≤ M ∧ M₀ ≤ M ∧
      (∀ x, |g x| ≤ M) ∧ (∀ x, |deriv g x| ≤ M) ∧
      (∀ x, |deriv (deriv g) x| ≤ M) ∧ (∀ x, |iteratedDeriv 3 g x| ≤ M) := by
  intro g
  have hg : ContDiff ℝ ∞ g := Real.contDiff_exp.comp (contDiff_const.mul hψ)
  have hLeft x (hx : x ≤ a) : g x = Real.exp (ν*l) := by simp only [g,hL x hx]
  have hRight x (hx : b ≤ x) : g x = Real.exp (ν*r) := by simp only [g,hR x hx]
  exact exists_shortRange_taylor_bound hg hLeft hRight M₀

end LevyProbe
