module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Uniform cumulative comparison of even densities of the same total mass. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Interval

namespace LevyProbe

private theorem integral_Iic_eq_center_add_interval_of_nonneg {f : ℝ → ℝ}
    (hf : Integrable f) {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Iic x, f y) = (∫ y in Iic (0 : ℝ), f y)+(∫ y in 0..x, f y) := by
  have hSplit : Iic x = Iic 0 ∪ Ioc 0 x := by
    ext y
    constructor
    · intro hy
      by_cases h : y ≤ 0
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_not_ge h,hy⟩
    · rintro (h|h)
      · exact h.trans hx
      · exact h.2
  have hDisjoint : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) :=
    Set.disjoint_left.2 (fun _ h₀ h₁ => not_lt_of_ge h₀ h₁.1)
  rw [hSplit,setIntegral_union hDisjoint measurableSet_Ioc hf.integrableOn hf.integrableOn,
    intervalIntegral.integral_of_le hx]

private theorem integral_Iic_eq_integral_Ioi_neg_of_even {f : ℝ → ℝ} (hEven : Function.Even f)
    (x : ℝ) : (∫ y in Iic x, f y) = ∫ y in Ioi (-x), f y := by
  have h := integral_comp_neg_Iic x f
  have hSym (y : ℝ) : f (-y) = f y := hEven y
  simpa only [hSym] using h

private theorem integral_Iic_zero_eq_half_of_even {f : ℝ → ℝ}
    (hf : Integrable f) (hEven : Function.Even f) :
    (∫ y in Iic (0 : ℝ), f y) = (∫ y, f y)/2 := by
  have hSplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hf
  rw [compl_Iic] at hSplit
  have hEq := integral_Iic_eq_integral_Ioi_neg_of_even hEven 0
  rw [neg_zero] at hEq
  linarith only [hSplit,hEq]

/-- Bulk comparison between zero and a cutoff for two nonnegative even
densities of equal mass extends to every left half-line. The error outside
the cutoff also uses the tail of the reference density. -/
theorem abs_leftHalfLine_integral_sub_le_of_even_equal_mass
    {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hfEven : Function.Even f) (hgEven : Function.Even g)
    (hTotal : (∫ y, f y) = ∫ y, g y) {R A B : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hBulk : ∀ x ∈ Icc 0 R, |∫ y in 0..x, f y-g y| ≤ A)
    (hTail : (∫ y in Ioi R, g y) ≤ B) :
    ∀ x : ℝ, |(∫ y in Iic x, f y)-(∫ y in Iic x, g y)| ≤ A+B := by
  let F (x : ℝ) := ∫ y in Iic x, f y
  let G (x : ℝ) := ∫ y in Iic x, g y
  let U (x : ℝ) := ∫ y in Ioi x, f y
  let V (x : ℝ) := ∫ y in Ioi x, g y
  have hF₀ : F 0 = G 0 := by
    unfold F G
    rw [integral_Iic_zero_eq_half_of_even hf hfEven,integral_Iic_zero_eq_half_of_even hg hgEven,
      hTotal]
  have hV₀ (x : ℝ) : 0 ≤ V x := integral_nonneg (fun y => hg₀ y)
  have hU₀ (x : ℝ) : 0 ≤ U x := integral_nonneg (fun y => hf₀ y)
  have hB : 0 ≤ B := (hV₀ R).trans hTail
  have hComplement (x : ℝ) : F x-G x = V x-U x := by
    have hF := integral_add_compl (s := Iic x) measurableSet_Iic hf
    have hG := integral_add_compl (s := Iic x) measurableSet_Iic hg
    rw [compl_Iic] at hF hG
    change F x+U x = ∫ y, f y at hF
    change G x+V x = ∫ y, g y at hG
    linarith only [hF,hG,hTotal]
  have hCore (x : ℝ) (hx : x ∈ Icc 0 R) : |F x-G x| ≤ A := by
    have hEq : F x-G x = ∫ y in 0..x, f y-g y := by
      have hf' := integral_Iic_eq_center_add_interval_of_nonneg hf hx.1
      have hg' := integral_Iic_eq_center_add_interval_of_nonneg hg hx.1
      change F x = F 0+_ at hf'
      change G x = G 0+_ at hg'
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable) (hg.intervalIntegrable)]
      linarith only [hf',hg',hF₀]
    rw [hEq]
    exact hBulk _ hx
  have hUR : U R ≤ A+B := by
    have h := (abs_le.mp (hCore R ⟨hR,le_rfl⟩)).1
    rw [hComplement] at h
    linarith only [h,hTail]
  have hPos (x : ℝ) (hx : 0 ≤ x) : |F x-G x| ≤ A+B := by
    by_cases h : x ≤ R
    · exact (hCore x ⟨hx,h⟩).trans (le_add_of_nonneg_right hB)
    · have hRx : R ≤ x := le_of_not_ge h
      have hS : Ioi x ⊆ Ioi R := fun _ hy => hRx.trans_lt hy
      have hU : U x ≤ U R := setIntegral_mono_set hf.integrableOn
        (ae_of_all _ hf₀) (ae_of_all _ fun _ hy => hS hy)
      have hV : V x ≤ V R := setIntegral_mono_set hg.integrableOn
        (ae_of_all _ hg₀) (ae_of_all _ fun _ hy => hS hy)
      rw [hComplement]
      exact abs_le.mpr ⟨by linarith only [hU,hUR,hV₀ x],by linarith only [hV,hTail,hU₀ x,hA]⟩
  intro x
  change |F x-G x| ≤ A+B
  rcases le_total 0 x with h|h
  · exact hPos x h
  · have hF : F x = U (-x) := integral_Iic_eq_integral_Ioi_neg_of_even hfEven x
    have hG : G x = V (-x) := integral_Iic_eq_integral_Ioi_neg_of_even hgEven x
    have h' := hPos (-x) (neg_nonneg.mpr h)
    rw [hComplement (-x),abs_sub_comm] at h'
    rwa [hF,hG]

end LevyProbe
