module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The filled Wick kernel retains its off-diagonal bound at an equal
spectral argument by approaching along the same horizontal interval. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- A norm bound on a nondegenerate closed horizontal spectral interval
extends across one excluded point by continuity within that interval. -/
theorem norm_le_of_continuousOn_shiftHorizontal_off_point
    {F : ℂ → ℂ} {a b M : ℝ} {z q : ℂ} (hab : a < b) (hq : q.re ∈ Icc a b)
    (hF : ContinuousOn F {w : ℂ | w.re ∈ Icc a b ∧ w.im = q.im})
    (hB : ∀ w : ℂ, w.re ∈ Icc a b → w.im = q.im → z ≠ w → ‖F w‖ ≤ M) :
    ‖F q‖ ≤ M := by
  by_cases h : z = q
  · subst z
    let S : Set ℂ := {w : ℂ | w.re ∈ Icc a b ∧ w.im = q.im}
    have hqS : q ∈ S := ⟨hq,rfl⟩
    obtain ⟨u,hu,hqu⟩ : ∃ u ∈ Icc a b, q.re ≠ u := by
      by_cases hh : q.re = a
      · exact ⟨b,⟨hab.le,le_rfl⟩,hh.trans_ne hab.ne⟩
      · exact ⟨a,⟨le_rfl,hab.le⟩,hh⟩
    let c (n : ℕ) : ℝ := 1/((n : ℝ)+1)
    let x (n : ℕ) : ℝ := q.re+c n*(u-q.re)
    let v (n : ℕ) : ℂ := (x n : ℂ)+(q.im : ℂ)*Complex.I
    have hc (n : ℕ) : 0 < c n := by unfold c; positivity
    have hc₁ (n : ℕ) : c n ≤ 1 := by
      unfold c
      exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hx (n : ℕ) : x n ∈ Icc a b := by
      have he : x n = (1-c n)*q.re+c n*u := by unfold x; ring
      rw [he]
      have h₀ : 0 ≤ 1-c n := sub_nonneg.mpr (hc₁ n)
      exact ⟨by
        have h := add_le_add (mul_le_mul_of_nonneg_left hq.1 h₀)
          (mul_le_mul_of_nonneg_left hu.1 (hc n).le)
        linarith only [h],
        by
          have h := add_le_add (mul_le_mul_of_nonneg_left hq.2 h₀)
            (mul_le_mul_of_nonneg_left hu.2 (hc n).le)
          linarith only [h]⟩
    have hVr (n : ℕ) : (v n).re = x n := by simp [v,Complex.mul_re]
    have hVi (n : ℕ) : (v n).im = q.im := by simp [v,Complex.mul_im]
    have hv (n : ℕ) : v n ∈ S := ⟨(hVr n).symm ▸ hx n,hVi n⟩
    have hNe (n : ℕ) : q ≠ v n := by
      intro he
      have hEq : q.re = x n := (congrArg Complex.re he).trans (hVr n)
      have hP : c n*(u-q.re) = 0 := by unfold x at hEq; linarith only [hEq]
      exact (mul_ne_zero (hc n).ne' (sub_ne_zero.mpr hqu.symm)) hP
    have hc₀ : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hx₀ : Tendsto x atTop (𝓝 q.re) := by
      simpa only [x,zero_mul,add_zero] using
        (tendsto_const_nhds (x := q.re)).add (hc₀.mul_const (u-q.re))
    have hv₀ : Tendsto v atTop (𝓝 q) := by
      simpa only [v,Function.comp_apply,Complex.re_add_im] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hx₀).add
          (tendsto_const_nhds (x := (q.im : ℂ)*Complex.I))
    have hvS : Tendsto v atTop (𝓝[S] q) :=
      tendsto_nhdsWithin_iff.2 ⟨hv₀,Eventually.of_forall hv⟩
    exact le_of_tendsto ((hF q hqS).norm.tendsto.comp hvS)
      (Eventually.of_forall fun n => hB (v n) ((hv n).1) (hVi n) (hNe n))
  · exact hB q hq rfl h

end LevyProbe
