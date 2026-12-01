module

public import Gaussian.GOEAtomPartitionSign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! Extend the odd Hermite system by a single oscillator at the added largest point.
Its evaluation determinant vanishes unless exactly one argument is the added point. -/

@[expose] public section

noncomputable section

open Equiv Matrix MeasureTheory TauCeti
open scoped BigOperators Matrix

namespace LevyProbe

/-- Real Hermite functions vanish at the added point. The final function is
supported at that point with the normalization of the odd skew moment. -/
def goeExtendedHermite (n : ℕ) (i : Fin (n + 1)) (x : WithTop ℝ) : ℝ :=
  Fin.lastCases (if x = ⊤ then -2 else 0)
    (fun j => if x = ⊤ then 0 else hermiteFunction j (x.untopD 0)) i

@[simp] theorem goeExtendedHermite_castSucc_coe (n : ℕ) (i : Fin n) (x : ℝ) :
    goeExtendedHermite n i.castSucc x = hermiteFunction i x := by
  simp [goeExtendedHermite]

@[simp] theorem goeExtendedHermite_castSucc_top (n : ℕ) (i : Fin n) :
    goeExtendedHermite n i.castSucc ⊤ = 0 := by
  simp [goeExtendedHermite]

@[simp] theorem goeExtendedHermite_last_coe (n : ℕ) (x : ℝ) :
    goeExtendedHermite n (Fin.last n) x = 0 := by
  simp [goeExtendedHermite]

@[simp] theorem goeExtendedHermite_last_top (n : ℕ) :
    goeExtendedHermite n (Fin.last n) ⊤ = -2 := by
  simp [goeExtendedHermite]

theorem measurable_goeExtendedHermite (n : ℕ) (i : Fin (n + 1)) :
    Measurable (goeExtendedHermite n i) := by
  apply WithTop.measurable_of_measurable_comp_coe
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simpa using (continuous_hermiteFunction i.val).measurable

/-- With every real point in order followed by the largest point, the extra
row and column contribute only the constant diagonal block. -/
theorem det_goeExtendedHermite_snoc_top (n : ℕ) (x : Fin n → ℝ) :
    (evaluationMatrix (goeExtendedHermite n) (Fin.snoc (fun i => (x i : WithTop ℝ)) ⊤)).det =
      -2 * (hermiteEvaluationMatrix n x).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let y : Fin (n + 1) → WithTop ℝ := Fin.snoc (fun i => (x i : WithTop ℝ)) ⊤
  let A := evaluationMatrix (goeExtendedHermite n) y
  let B : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => -2
  have hEq : A.submatrix e e = Matrix.fromBlocks (hermiteEvaluationMatrix n x) 0 0 B := by
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j)
    · change goeExtendedHermite n i.castSucc (y j.castSucc) = hermiteFunction i (x j)
      simp [y]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change goeExtendedHermite n i.castSucc (y (Fin.last n)) = 0
      simp [y]
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change goeExtendedHermite n (Fin.last n) (y j.castSucc) = 0
      simp [y]
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      change goeExtendedHermite n (Fin.last n) (y (Fin.last n)) = -2
      simp [y]
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self e A, hEq, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_one]
  exact mul_comm _ _

/-- If there is no added point, the evaluation determinant has a zero row. -/
theorem det_goeExtendedHermite_eq_zero_of_finite (n : ℕ) (x : Fin (n + 1) → WithTop ℝ)
    (hx : ∀ i, x i ≠ ⊤) : (evaluationMatrix (goeExtendedHermite n) x).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (i := Fin.last n)
  intro j
  change goeExtendedHermite n (Fin.last n) (x j) = 0
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hx j)
  rw [show x j = (r : WithTop ℝ) from hr.symm]
  exact goeExtendedHermite_last_coe n r

/-- The extended determinant has a constant sign on increasing tuples. -/
theorem det_goeExtendedHermite_nonpos_of_strictMono (n : ℕ) {x : Fin (n + 1) → WithTop ℝ}
    (hx : StrictMono x) : (evaluationMatrix (goeExtendedHermite n) x).det ≤ 0 := by
  by_cases h : x (Fin.last n) = ⊤
  · let y (i : Fin n) := (x i.castSucc).untopD 0
    have hFinite (i : Fin n) : x i.castSucc ≠ ⊤ :=
      (hx (Fin.castSucc_lt_last i)).ne_top
    have hy (i : Fin n) : (y i : WithTop ℝ) = x i.castSucc := by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hFinite i)
      simp [y, ← hr]
    have hMono : StrictMono y := by
      intro i j hij
      have hh : (y i : WithTop ℝ) < (y j : WithTop ℝ) := by
        rw [hy, hy]
        exact hx (Fin.castSucc_lt_castSucc_iff.mpr hij)
      exact WithTop.coe_lt_coe.mp hh
    have hX : x = Fin.snoc (fun i => (y i : WithTop ℝ)) ⊤ := by
      funext i
      induction i using Fin.lastCases with
      | last => simpa using h
      | cast i => simpa only [Fin.snoc_castSucc] using (hy i).symm
    obtain ⟨c, hc, hdet⟩ := hermiteEvaluationMatrix_det_eq_pos_mul_vandermonde n
    rw [hX, det_goeExtendedHermite_snoc_top, hdet y, Matrix.det_vandermonde]
    have hV : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, (y j - y i) :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (hMono.monotone (Finset.mem_Ioi.mp hj).le)
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg hc.le (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) hV))
  · rw [det_goeExtendedHermite_eq_zero_of_finite]
    intro i hi
    exact h (top_unique (hi ▸ hx.monotone (Fin.le_last i)))

end LevyProbe
