module

public import Limiting.AngularDiagonalGridTail
import Mathlib.Algebra.Order.Floor.Semiring

/-! The weighted bounded-difference estimate at its exact fractional threshold. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

private theorem angularSmoothingExponent {p s v : ℝ} (hp : 0 < p) (hs : 0 < s) (hv : 0 < v) :
    let ε := (v / 160) ^ (1 / s)
    (v / 4) ^ 2 / (32 * (6 * p * ε ^ (s - 1)) ^ 2) =
      v ^ (2 / s) / (512 * (6 * p) ^ 2 * (160 : ℝ) ^ (2 * (1 - s) / s)) := by
  dsimp only
  let e := 2 * (1 - s) / s
  let ε := (v / 160) ^ (1 / s)
  have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hv (by norm_num)) _
  have hE : (ε ^ (s - 1)) ^ 2 = (v / 160) ^ (-(e)) := by
    unfold ε
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (div_nonneg hv.le (by norm_num)) _),
      ← Real.rpow_mul (div_nonneg hv.le (by norm_num))]
    congr 1
    unfold e
    field_simp
    ring
  have hP : (v / 160) ^ (-e) = (160 : ℝ) ^ e / v ^ e := by
    rw [Real.div_rpow hv.le (by norm_num), Real.rpow_neg hv.le, Real.rpow_neg (by norm_num : 0 ≤ (160 : ℝ))]
    field_simp [(Real.rpow_pos_of_pos hv e).ne', (Real.rpow_pos_of_pos (by norm_num : 0 < (160 : ℝ)) e).ne']
  have hV : v ^ 2 * v ^ e = v ^ (2 / s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hv]
    congr 1
    unfold e
    field_simp
    ring
  change (v / 4) ^ 2 / (32 * (6 * p * ε ^ (s - 1)) ^ 2) =
    v ^ (2 / s) / (512 * (6 * p) ^ 2 * (160 : ℝ) ^ e)
  rw [mul_pow, hE, hP, ← hV]
  have hvE := (Real.rpow_pos_of_pos hv e).ne'
  have h160 := (Real.rpow_pos_of_pos (by norm_num : 0 < (160 : ℝ)) e).ne'
  field_simp
  ring

private theorem measureReal_angularDiagonalConcentration_small {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p)
    {n : ℕ} (hn : 0 < n) (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ]
    (E η : ℝ) (hη : 0 < η) (hTail : AngularDiagonalScalarTail μ E η)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) :
    let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
    let B := 24 * (320 : ℝ) ^ (1 / s)
    let C := 512 * (6 * p) ^ 2 * (160 : ℝ) ^ (2 * (1 - s) / s)
    μ.real {x | v ≤ ‖A x - ∫ y, A y ∂μ‖} ≤
      B * v ^ (-1 / s) * Real.exp (-(n : ℝ) * v ^ (2 / s) / C) := by
  dsimp only
  let ε := (v / 160) ^ (1 / s)
  let R := (320 / v) ^ (1 / s)
  let M := ⌈R⌉₊
  let t := v / 4
  have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hv (by norm_num)) _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one (div_nonneg hv.le (by norm_num))
    ((div_le_one (by norm_num : 0 < (160 : ℝ))).2 (by linarith)) (one_div_nonneg.mpr hs.le)
  have hR0 : 1 ≤ R :=
    Real.one_le_rpow ((le_div_iff₀ hv).2 (by linarith)) (one_div_nonneg.mpr hs.le)
  have hR : 0 < R := zero_lt_one.trans_le hR0
  have hM : 0 < M := Nat.one_le_ceil_iff.mpr hR
  have ht : 0 ≤ t := (div_pos hv (by norm_num)).le
  have hSmooth : ε ^ s = v / 160 := by
    unfold ε
    rw [← Real.rpow_mul (div_nonneg hv.le (by norm_num)), one_div_mul_cancel hs.ne', Real.rpow_one]
  have hMesh : ((M : ℝ)⁻¹) ^ s ≤ v / 320 := by
    have hMR : R ≤ (M : ℝ) := Nat.le_ceil _
    have hInv := (inv_le_inv₀ (Nat.cast_pos.mpr hM) hR).mpr hMR
    refine (Real.rpow_le_rpow (inv_nonneg.mpr (Nat.cast_nonneg _)) hInv hs.le).trans_eq ?_
    rw [Real.inv_rpow hR.le]
    unfold R
    rw [← Real.rpow_mul (div_nonneg (by norm_num) hv.le), one_div_mul_cancel hs.ne', Real.rpow_one, inv_div]
  have hSplit : 40 * ε ^ s + t + 80 * ((M : ℝ)⁻¹) ^ s < v := by
    rw [hSmooth]
    dsimp [t]
    linarith
  have hSize : (M : ℝ) + 1 ≤ 3 * R := by
    have h := (Nat.ceil_lt_add_one hR.le).le
    change (M : ℝ) ≤ R + 1 at h
    linarith
  have hB : 8 * ((M : ℝ) + 1) ≤ (24 * (320 : ℝ) ^ (1 / s)) * v ^ (-1 / s) := by
    calc
      _ ≤ 8 * (3 * R) := mul_le_mul_of_nonneg_left hSize (by norm_num)
      _ = _ := by
        unfold R
        rw [Real.div_rpow (by norm_num) hv.le, neg_div, Real.rpow_neg hv.le]
        ring
  have hExp : -(n : ℝ) * t ^ 2 / (32 * (6 * p * ε ^ (s - 1)) ^ 2) =
      -(n : ℝ) * v ^ (2 / s) / (512 * (6 * p) ^ 2 * (160 : ℝ) ^ (2 * (1 - s) / s)) := by
    rw [mul_div_assoc, mul_div_assoc, angularSmoothingExponent hp hs hv]
  have h := measureReal_norm_centeredAngularDiagonalAverage_grid_tail_le hn μ E η hη hTail
    hp hp₁ hs hsP hε hε₁ ht hM hSplit
  dsimp only at h
  rw [hExp] at h
  exact h.trans (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)

/-- The normalized finite resolvent diagonal concentrates in the weighted norm. -/
theorem exists_angularDiagonalConcentration {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hsP : s < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n → ∀ μ : Measure (UpperEntries n), [IsProbabilityMeasure μ] →
      ∀ E η : ℝ, ∀ hη : 0 < η, AngularDiagonalScalarTail μ E η → ∀ {v : ℝ}, 0 < v →
      let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
      μ.real {x | v ≤ ‖A x - ∫ y, A y ∂μ‖} ≤
        C * v ^ (-1 / s) * Real.exp (-(n : ℝ) * v ^ (2 / s) / C) := by
  let B := 24 * (320 : ℝ) ^ (1 / s)
  let D := 512 * (6 * p) ^ 2 * (160 : ℝ) ^ (2 * (1 - s) / s)
  let C := B * (4 : ℝ) ^ (1 / s) + D * (4 : ℝ) ^ (2 / s)
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  have hC1 : B * (4 : ℝ) ^ (1 / s) ≤ C := le_add_of_nonneg_right (by positivity)
  have hC2 : D * (4 : ℝ) ^ (2 / s) ≤ C := le_add_of_nonneg_left (by positivity)
  have hCB : B ≤ C := (le_mul_of_one_le_right hB.le (Real.one_le_rpow (by norm_num)
    (one_div_nonneg.mpr hs.le))).trans hC1
  have hCD : D ≤ C := (le_mul_of_one_le_right hD.le (Real.one_le_rpow (by norm_num)
    (div_nonneg (by norm_num) hs.le))).trans hC2
  refine ⟨C, hC, ?_⟩
  intro n hn μ _ E η hη hTail v hv
  dsimp only
  let A := angularDiagonalAverage (n := n) hp hp₁ hs E η hη 0 le_rfl
  let S (x : UpperEntries n) := A x - ∫ y, A y ∂μ
  change μ.real {x | v ≤ ‖S x‖} ≤ _
  by_cases hv₁ : v ≤ 1
  · have h := measureReal_angularDiagonalConcentration_small hp hp₁ hs hsP hn μ E η hη hTail hv hv₁
    change μ.real {x | v ≤ ‖S x‖} ≤ B * v ^ (-1 / s) * Real.exp (-(n : ℝ) * v ^ (2 / s) / D) at h
    refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hv.le _)) ?_
      (Real.exp_pos _).le (by positivity))
    apply Real.exp_le_exp.mpr
    simp only [neg_mul, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hD hCD
  have hS (x : UpperEntries n) : ‖S x‖ ≤ 4 := by
    have hA (y : UpperEntries n) : ‖A y‖ ≤ 2 := by
      simpa only [add_zero, Real.one_rpow, mul_one] using norm_angularDiagonalAverage_le hn hp hp₁ hs E η hη
        (ε := 0) le_rfl y
    have hI : ‖∫ y, A y ∂μ‖ ≤ 2 := by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hA)
    exact ((norm_sub_le _ _).trans (add_le_add (hA x) hI)).trans_eq (by norm_num)
  by_cases hv₄ : v ≤ 4
  · have hv₁' : (1 : ℝ) ≤ v := (lt_of_not_ge hv₁).le
    have hSub : {x | v ≤ ‖S x‖} ⊆ {x | (1 : ℝ) ≤ ‖S x‖} := fun _ hx => hv₁'.trans hx
    have h := measureReal_angularDiagonalConcentration_small hp hp₁ hs hsP hn μ E η hη hTail
      (v := 1) zero_lt_one le_rfl
    have hSmall : μ.real {x | (1 : ℝ) ≤ ‖S x‖} ≤ B * Real.exp (-(n : ℝ) / D) := by
      simpa only [S, A, Real.one_rpow, mul_one] using h
    have hF : B ≤ C * v ^ (-1 / s) := by
      have hV := Real.rpow_le_rpow hv.le hv₄ (one_div_nonneg.mpr hs.le)
      have hBV := (mul_le_mul_of_nonneg_left hV hB.le).trans hC1
      rw [neg_div, Real.rpow_neg hv.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hv _)).mpr hBV
    have hE : Real.exp (-(n : ℝ) / D) ≤ Real.exp (-(n : ℝ) * v ^ (2 / s) / C) := by
      apply Real.exp_le_exp.mpr
      simp only [neg_mul, neg_div, neg_le_neg_iff]
      apply (div_le_div_iff₀ hC hD).mpr
      have hV : v ^ (2 / s) ≤ (4 : ℝ) ^ (2 / s) :=
        Real.rpow_le_rpow hv.le hv₄ (div_nonneg (by norm_num) hs.le)
      have hDV := (mul_le_mul_of_nonneg_left hV hD.le).trans hC2
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hDV (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    exact (measureReal_mono hSub).trans (hSmall.trans (mul_le_mul hF hE (Real.exp_pos _).le (by positivity)))
  have hEmpty : {x | v ≤ ‖S x‖} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    exact hv₄ (hx.trans (hS x))
  rw [hEmpty, measureReal_empty]
  positivity

end LevyProbe
