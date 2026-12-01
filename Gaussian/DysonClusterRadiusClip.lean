module

public import Gaussian.ShortRangeSmoothCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Smooth clipping of the squared radius away from zero, with a fixed upper plateau. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace LevyProbe

/-- A translated smooth cutoff leaves a neighborhood of `[a,b]` unchanged. Its
positive lower plateau can approach zero with `a`, and its upper plateau is below `2b`. -/
theorem exists_dysonCluster_radiusClip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧
      (∀ x, a/4 ≤ φ x ∧ φ x ≤ 2*b) ∧
      EqOn φ id (Ioo (a/2) (b+a/2)) ∧
      (∀ x ≤ 0, φ x = a/4) ∧ (∀ x ≥ b+a, φ x = b+3*a/4) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨K,hK,hCut⟩ := exists_shortRange_smoothCutoff
  obtain ⟨ψ,hψ,hOdd,hCore,hRight,hDer,_⟩ := hCut (show 0 ≤ b/2 by positivity)
    (show 0 < a/2 by positivity)
  let c := (a+b)/2
  let φ (x : ℝ) := c-ψ (x-c)
  have hSub : ContDiff ℝ ∞ (fun x : ℝ => x-c) := contDiff_id.sub contDiff_const
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (hψ.comp hSub)
  have hMono : Monotone φ := by
    apply monotone_of_deriv_nonneg (hφ.differentiable (by simp))
    intro x
    have hψD : HasDerivAt ψ (deriv ψ (x-c)) (x-c) :=
      (hψ.differentiable (by simp) (x-c)).hasDerivAt
    have hArg : HasDerivAt (fun t : ℝ => t-c) 1 x := (hasDerivAt_id x).sub_const c
    have h : HasDerivAt φ (-(deriv ψ (x-c)*1)) x := (hψD.comp x hArg).const_sub c
    rw [h.deriv]
    simpa only [mul_one] using (hDer (x-c)).1
  have hL (x : ℝ) (hx : x ≤ 0) : φ x = a/4 := by
    have hh : b/2+a/2 ≤ -(x-c) := by dsimp only [c]; linarith
    have h := hRight (-(x-c)) hh
    rw [hOdd] at h
    unfold φ c
    linarith only [h]
  have hR (x : ℝ) (hx : b+a ≤ x) : φ x = b+3*a/4 := by
    have hh : b/2+a/2 ≤ x-c := by dsimp only [c]; linarith
    have h := hRight (x-c) hh
    unfold φ c
    linarith only [h]
  refine ⟨φ,hφ,hMono,fun x => ⟨?_,?_⟩,?_,hL,hR⟩
  · rcases le_total x 0 with hx | hx
    · exact (hL x hx).ge
    · simpa only [hL 0 le_rfl] using hMono hx
  · have hMax : b+3*a/4 ≤ 2*b := by linarith
    rcases le_total x (b+a) with hx | hx
    · exact (hMono hx).trans (le_trans (hR (b+a) le_rfl).le hMax)
    · exact (hR x hx).le.trans hMax
  · intro x hx
    have hAbs : |x-c| ≤ b/2 := by
      rw [abs_le]
      constructor <;> dsimp only [c] <;> linarith only [hx.1,hx.2]
    change c-ψ (x-c) = x
    rw [hCore (x-c) hAbs]
    ring

end LevyProbe
