module

public import Gaussian.DeformedShiftNativeDeletion
public import Gaussian.DeformedShiftHighDeletion
public import Gaussian.DeformedShiftCovarianceEnvelope

/-! The native centered deletion bound glues to the unrestricted real
energy high-height Schur chart without an artificial spectral gap.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace LevyProbe

/-- With the original quadratic time restriction, the actual (6.69)
bound holds on the whole thickened native strip and on every high line. -/
theorem eventually_deformedShift_native_deletionTrace_ward_all_heights
    {δ A : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
        0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
        RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
        (∀ j k, j ≠ k → symmetricFill u j k = 0) →
        ∀ z : ℂ, 2*(n : ℝ)^(4*δ-1) ≤ |z.im| →
        (z.re ∈ Icc (E₀-r/4) (E₀+r/4) ∨ H/2 ≤ |z.im|) →
        ∀ i : Fin n,
          let μ := gaussianFrom u t
          (∫ w, ‖deformedShiftDeletionTrace i z w-
            (∫ v, deformedShiftDeletionTrace i z v ∂μ)‖^2 ∂μ) ≤ C/((n : ℝ)*|z.im|^3) := by
  intro H
  let h := H/4
  let τ := min 1 (min h (h^2/4))
  have hH : 0 < H := by unfold H; positivity
  have hh : 0 < h := by unfold h; positivity
  have hτ : 0 < τ := lt_min zero_lt_one (lt_min hh (by positivity))
  obtain ⟨C₁,hC₁,hLow⟩ := eventually_deformedShift_native_deletionTrace_ward_of_window hδ hδ₄ hA
  obtain ⟨C₂,hC₂,hHigh⟩ := eventually_integral_norm_sq_centered_deformedShift_deletionTrace_le_of_large_height hh
  let C := max C₁ C₂
  have hSmall : Tendsto (fun n : ℕ => (n : ℝ)^(-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC₁.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hLow,hHigh,hSmall.eventually_le_const hτ,
    eventually_gt_atTop (0:ℕ)] with n hLow hHigh hτn hn
  intro u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₀ ht₂ hu z hzLo hzD i
  let a := |z.im|
  let μ := gaussianFrom u t
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNT := Real.rpow_pos_of_pos hN (-δ)
  have ha : 0 < a := (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN _)).trans_le hzLo
  have ht : 0 < t := (mul_pos (Real.rpow_pos_of_pos hN δ)
    ((Real.rpow_pos_of_pos hN (δ-1)).trans_le hη₀)).trans_le ht₀
  have hr₂ : r^2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  have ht₁ : t ≤ (n : ℝ)^(-δ)*r :=
    ht₂.trans (mul_le_mul_of_nonneg_left hr₂ hNT.le)
  simp_rw [deformedShiftDeletionTrace_eq_normalized]
  by_cases hzH : H/2 ≤ a
  · have htCouple : (n : ℝ)^(-δ)*r ≤ (n : ℝ)^(-δ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₁ hNT.le
    have htτ : t ≤ τ := ht₁.trans (htCouple.trans hτn)
    have hHeight : 2*h ≤ a := by unfold h; linarith only [hzH]
    exact (hHigh u hu i t ht htτ z hHeight).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hzE := hzD.resolve_right hzH
    exact (hLow u E₀ r η₀ t hr hr₁ hη₀ hWin hReg ht₀ ht₁ hu z hzE hzLo (Or.inr ht₂)
      (le_of_not_ge hzH) i).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end LevyProbe
