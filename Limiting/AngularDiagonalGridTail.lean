module

public import Limiting.AngularDiagonalTest
public import Limiting.AngularGrid

/-! A mesh estimate for the centered weighted resolvent diagonal. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Real

namespace LevyProbe

private theorem norm_angularProfileValueEval_le (a : AngularSegment) (F : AngularProfilePair) :
    ‖angularProfileValueEval a F‖ ≤ ‖F‖ :=
  (F.1.norm_coe_le_norm a).trans (le_max_left _ _)

private theorem norm_angularProfileDerivativeEval_le (a : AngularSegment) (F : AngularProfilePair) :
    ‖angularProfileDerivativeEval a F‖ ≤ ‖F‖ :=
  (F.2.norm_coe_le_norm a).trans (le_max_right _ _)

private theorem norm_eval_centeredAngularDiagonalAverage_sub_le {n : ℕ} (hn : 0 < n)
    {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (E η : ℝ) (hη : 0 < η)
    {ε : ℝ} (hε : 0 ≤ ε) (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ]
    (L₁ L₂ : AngularProfilePair →L[ℂ] ℂ) {H : ℝ}
    (h : ∀ (x : UpperEntries n) (j : Fin n),
      let U := angularWeightedProfilePair (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)
        (angularDiagonalCoefficient E η hη ε hε j x)
      ‖L₁ U - L₂ U‖ ≤ H) (x : UpperEntries n) :
    let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε
    let S := A x - ∫ y, A y ∂μ
    ‖L₁ S - L₂ S‖ ≤ 2 * H := by
  dsimp only
  let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε
  let C := L₁ - L₂
  let M := ∫ y, A y ∂μ
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hI : Integrable A μ := integrable_angularDiagonalAverage hn hp hp₁ hs E η hη hε μ
  have hP (y : UpperEntries n) : ‖C (A y)‖ ≤ H := by
    let U (j : Fin n) := angularWeightedProfilePair (r := 1 - p + s) hp hp₁ (by linarith) (by linarith)
      (angularDiagonalCoefficient E η hη ε hε j y)
    have hB := norm_angularWeightedAverage_eval_sub_le n U (fun _ => (1 : ℂ)) L₁ L₂ (h y)
    have hOne : (∑ _j : Fin n, ‖(1 : ℂ)‖) / (n : ℝ) = 1 := by
      simp [nsmul_eq_mul, hn'.ne']
    rw [hOne, mul_one] at hB
    exact hB
  have hM : ‖C M‖ ≤ H := by
    have hEq : C M = ∫ y, C (A y) ∂μ :=
      ((C.restrictScalars ℝ).integral_comp_comm hI).symm
    rw [hEq]
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hP)
  change ‖C (A x - M)‖ ≤ _
  rw [map_sub]
  exact ((norm_sub_le _ _).trans (add_le_add (hP x) hM)).trans_eq (by ring)

private theorem norm_centeredAngularDiagonalAverage_coordinate_sub_le {n : ℕ} (hn : 0 < n)
    {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p)
    (E η : ℝ) (hη : 0 < η) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ] (x : UpperEntries n)
    (a b : AngularSegment) :
    let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε
    let S := A x - ∫ y, A y ∂μ
    ‖S.1 a - S.1 b‖ ≤ 80 * |(a : ℝ) - (b : ℝ)| ^ s ∧
      ‖S.2 a - S.2 b‖ ≤ 80 * |(a : ℝ) - (b : ℝ)| ^ s := by
  dsimp only
  have hC (y : UpperEntries n) (j : Fin n) :
      ‖(angularDiagonalCoefficient E η hη ε hε j y : ℂ)‖ ^ p ≤ 2 := by
    have h := (norm_angularDiagonalCoefficient_le E η hη ε hε j y).trans (by linarith : 1 + ε ≤ 2)
    exact (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hp₁.le).trans_eq (Real.rpow_one _))
  have hA (y : UpperEntries n) (j : Fin n) :
      ‖angularPowerProfile p (angularDiagonalCoefficient E η hη ε hε j y : ℂ) a -
        angularPowerProfile p (angularDiagonalCoefficient E η hη ε hε j y : ℂ) b‖ ≤
        40 * |(a : ℝ) - (b : ℝ)| ^ s := by
    have h := norm_angularPowerProfile_sub_angle_le hp hp₁ hs hsP.le
      (angularDiagonalCoefficient E η hη ε hε j y).property a.property b.property
    have hC' : 8 * ‖(angularDiagonalCoefficient E η hη ε hε j y : ℂ)‖ ^ p ≤ 40 := by
      linarith [hC y j]
    exact h.trans (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (abs_nonneg _) _))
  have hD (y : UpperEntries n) (j : Fin n) :
      ‖angularWeightedPowerDerivative p (1 - p + s) (angularDiagonalCoefficient E η hη ε hε j y : ℂ) a -
        angularWeightedPowerDerivative p (1 - p + s) (angularDiagonalCoefficient E η hη ε hε j y : ℂ) b‖ ≤
        40 * |(a : ℝ) - (b : ℝ)| ^ s := by
    have h := norm_angularWeightedPowerDerivative_sub_angle_le hp hp₁ hs hsP
      (angularDiagonalCoefficient E η hη ε hε j y).property a.property b.property
    have hC' := mul_le_mul (show 20 * p ≤ 20 by linarith) (hC y j)
      (show 0 ≤ ‖(angularDiagonalCoefficient E η hη ε hε j y : ℂ)‖ ^ p by positivity) (by norm_num)
    exact h.trans (mul_le_mul_of_nonneg_right (hC'.trans_eq (by norm_num))
      (Real.rpow_nonneg (abs_nonneg _) _))
  constructor
  · have h := norm_eval_centeredAngularDiagonalAverage_sub_le hn hp hp₁ hs E η hη hε μ
      (angularProfileValueEval a) (angularProfileValueEval b) hA x
    exact h.trans_eq (by ring)
  · have h := norm_eval_centeredAngularDiagonalAverage_sub_le hn hp hp₁ hs E η hη hε μ
      (angularProfileDerivativeEval a) (angularProfileDerivativeEval b) hD x
    exact h.trans_eq (by ring)

/-- The smoothed, centered profile tail after uniform angular interpolation. -/
theorem measureReal_norm_centeredAngularDiagonalAverage_grid_tail_le {n : ℕ} (hn : 0 < n)
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ] (E η : ℝ) (hη : 0 < η)
    (hTail : AngularDiagonalScalarTail μ E η) {p s ε t v : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (ht : 0 ≤ t) {M : ℕ} (hM : 0 < M)
    (hSplit : 40 * ε ^ s + t + 80 * ((M : ℝ)⁻¹) ^ s < v) :
    let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
    μ.real {x | v ≤ ‖A x - ∫ y, A y ∂μ‖} ≤
      (8 * ((M : ℝ) + 1)) * Real.exp (-(n : ℝ) * t ^ 2 / (32 * (6 * p * ε ^ (s - 1)) ^ 2)) := by
  dsimp only
  let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
  let S := angularDiagonalAverage (n := n) hp hp₁ hs E η hη ε hε.le
  let G (x : UpperEntries n) := S x - ∫ y, S y ∂μ
  let q := angularGridPoint M
  let e := Real.exp (-(n : ℝ) * t ^ 2 / (32 * (6 * p * ε ^ (s - 1)) ^ 2))
  let BadA : Set (UpperEntries n) := {x | v ≤ ‖A x - ∫ y, A y ∂μ‖}
  let BadV (j : Fin (M + 1)) : Set (UpperEntries n) := {x | t ≤ ‖(G x).1 (q j)‖}
  let BadD (j : Fin (M + 1)) : Set (UpperEntries n) := {x | t ≤ ‖(G x).2 (q j)‖}
  have hBV (j : Fin (M + 1)) : μ.real (BadV j) ≤ 4 * e :=
    measureReal_norm_smoothedAngularDiagonalEval_le hn μ E η hη hTail hp hp₁ hs hsP hε hε₁ ht
      (angularProfileValueEval (q j)) (norm_angularProfileValueEval_le (q j))
  have hBD (j : Fin (M + 1)) : μ.real (BadD j) ≤ 4 * e :=
    measureReal_norm_smoothedAngularDiagonalEval_le hn μ E η hη hTail hp hp₁ hs hsP hε hε₁ ht
      (angularProfileDerivativeEval (q j)) (norm_angularProfileDerivativeEval_le (q j))
  have hSub : BadA ⊆ (⋃ j, BadV j) ∪ (⋃ j, BadD j) := by
    intro x hx
    by_contra hOutside
    have hV (j : Fin (M + 1)) : ‖(G x).1 (q j)‖ ≤ t :=
      (lt_of_not_ge (fun h => hOutside (Or.inl (mem_iUnion.mpr ⟨j, h⟩)))).le
    have hD (j : Fin (M + 1)) : ‖(G x).2 (q j)‖ ≤ t :=
      (lt_of_not_ge (fun h => hOutside (Or.inr (mem_iUnion.mpr ⟨j, h⟩)))).le
    have hC (a b : AngularSegment) := norm_centeredAngularDiagonalAverage_coordinate_sub_le
      hn hp hp₁ hs hsP E η hη hε.le hε₁ μ x a b
    have hBound : ‖G x‖ ≤ t + 80 * ((M : ℝ)⁻¹) ^ s := norm_angularProfilePair_le_of_grid hM hs.le ht
      (by norm_num) (G x) hV hD (fun a b => (hC a b).1) (fun a b => (hC a b).2)
    have hSmooth := norm_centeredAngularDiagonalAverage_sub_smoothing_le hn hp hp₁ hs hsP E η hη hε.le hε₁ μ x
    have h := norm_add_le ((A x - ∫ y, A y ∂μ) - G x) (G x)
    rw [sub_add_cancel] at h
    have hTotal : ‖A x - ∫ y, A y ∂μ‖ ≤ 40 * ε ^ s + (t + 80 * ((M : ℝ)⁻¹) ^ s) := by
      exact h.trans (add_le_add hSmooth hBound)
    exact (not_lt_of_ge hx) (hTotal.trans_lt (by simpa only [add_assoc] using hSplit))
  have hU (C : Fin (M + 1) → Set (UpperEntries n)) (hC : ∀ j, μ.real (C j) ≤ 4 * e) :
      μ.real (⋃ j, C j) ≤ ((M : ℝ) + 1) * (4 * e) := by
    refine (measureReal_iUnion_fintype_le C).trans ?_
    calc
      _ ≤ ∑ _j : Fin (M + 1), 4 * e := Finset.sum_le_sum (fun j _ => hC j)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
  change μ.real BadA ≤ _
  calc
    _ ≤ μ.real ((⋃ j, BadV j) ∪ (⋃ j, BadD j)) := measureReal_mono hSub
    _ ≤ μ.real (⋃ j, BadV j) + μ.real (⋃ j, BadD j) := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (hU BadV hBV) (hU BadD hBD)).trans_eq (by unfold e; ring)

end LevyProbe
