module

public import Gaussian.GOEPfaffianReindex
public import Gaussian.GOEGUEDensityShape
import Gaussian.GOESortedChambers

/-! The real sign Pfaffian times the Hermite evaluation determinant is a
constant multiple of the absolute evaluation determinant, also at ties. -/

@[expose] public section

noncomputable section

open Equiv Matrix TauCeti
open scoped BigOperators Matrix

namespace LevyProbe

/-- Paired coordinates for an even collection of Hermite functions. -/
def goePairedHermiteOrder (m : ℕ) : GOEPairedIndex m ≃ Fin (m * 2) :=
  finProdFinEquiv

/-- Hermite evaluation family indexed by the pair coordinate order. -/
def goePairedHermite (m : ℕ) (i : GOEPairedIndex m) : ℝ → ℝ :=
  hermiteFunction (goePairedHermiteOrder m i)

/-- The sign matrix at any strictly increasing tuple in the Hermite order. -/
def goeCanonicalSign (m : ℕ) : Matrix (GOEPairedIndex m) (GOEPairedIndex m) ℝ :=
  Matrix.of fun i j => goeKernelSign ((goePairedHermiteOrder m i).val : ℝ)
    ((goePairedHermiteOrder m j).val : ℝ)

/-- Evaluation determinants vanish whenever two arguments coincide. -/
theorem det_evaluationMatrix_eq_zero_of_not_injective {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → X → ℝ) (x : ι → X) (hx : ¬Function.Injective x) :
    (evaluationMatrix f x).det = 0 := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hx
  exact (evaluationMatrix f x).det_zero_of_column_eq hne fun r => congrArg (f r) hij

private theorem det_pairedHermite_nonneg_of_strictMono (m : ℕ) {x : GOEPairedIndex m → ℝ}
    (hx : StrictMono (x ∘ (goePairedHermiteOrder m).symm)) :
    0 ≤ (evaluationMatrix (goePairedHermite m) x).det := by
  let e := goePairedHermiteOrder m
  let y := x ∘ e.symm
  have hMat : evaluationMatrix (goePairedHermite m) x =
      (hermiteEvaluationMatrix (m * 2) y).submatrix e e := by
    ext i j
    simp [hermiteEvaluationMatrix,evaluationMatrix,goePairedHermite,y,e]
  obtain ⟨c,hc,hdet⟩ := hermiteEvaluationMatrix_det_eq_pos_mul_vandermonde (m * 2)
  rw [hMat,Matrix.det_submatrix_equiv_self,hdet y,Matrix.det_vandermonde]
  have hGauss : 0 ≤ ∏ i, decimationGaussian (y i) := by
    apply Finset.prod_nonneg
    intro i _
    unfold decimationGaussian
    positivity
  have hV : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, (y j - y i) :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
      sub_nonneg.mpr (hx.monotone (Finset.mem_Ioi.mp hj).le)
  exact mul_nonneg hc.le (mul_nonneg hGauss hV)

private theorem sign_eq_goeCanonicalSign (m : ℕ) {x : GOEPairedIndex m → ℝ}
    (hx : StrictMono (x ∘ (goePairedHermiteOrder m).symm)) :
    (Matrix.of fun i j => goeKernelSign (x i) (x j)) = goeCanonicalSign m := by
  let e := goePairedHermiteOrder m
  ext i j
  have hEq (r : GOEPairedIndex m) : x r = (x ∘ e.symm) (e r) := by simp
  change goeKernelSign (x i) (x j) = goeKernelSign ((e i).val : ℝ) ((e j).val : ℝ)
  rw [hEq i,hEq j]
  have h₁ : (x ∘ e.symm) (e j) < (x ∘ e.symm) (e i) ↔ (e j).val < (e i).val := hx.lt_iff_lt
  have h₂ : (x ∘ e.symm) (e i) < (x ∘ e.symm) (e j) ↔ (e i).val < (e j).val := hx.lt_iff_lt
  simp only [goeKernelSign,h₁,h₂,Nat.cast_lt]

/-- `universalityperturbation2`: on the entire tuple space, the signed
de Bruijn integrand equals the absolute Hermite determinant times a
constant independent of the oscillator measure. -/
theorem det_pairedHermite_mul_goePfaffian_sign (m : ℕ) (x : GOEPairedIndex m → ℝ) :
    (evaluationMatrix (goePairedHermite m) x).det *
      goePfaffian (Matrix.of fun i j => goeKernelSign (x i) (x j)) =
        goePfaffian (goeCanonicalSign m) * |(evaluationMatrix (goePairedHermite m) x).det| := by
  classical
  by_cases hx : Function.Injective x
  · let e := goePairedHermiteOrder m
    let v := x ∘ e.symm
    let τ := _root_.Tuple.sort v
    let σ : Perm (GOEPairedIndex m) := e.trans (τ.trans e.symm)
    let y := x ∘ σ
    have hSort : StrictMono (y ∘ e.symm) := by
      have hV : Function.Injective v := hx.comp e.symm.injective
      have h := (_root_.Tuple.monotone_sort v).strictMono_of_injective (hV.comp τ.injective)
      have hVY : y ∘ e.symm = v ∘ τ := by
        funext i
        simp [y,σ,v]
      rwa [hVY]
    let M := evaluationMatrix (goePairedHermite m) x
    let N : Matrix (GOEPairedIndex m) (GOEPairedIndex m) ℝ := Matrix.of fun i j => goeKernelSign (x i) (x j)
    let c : ℝ := ((σ.sign : ℤ) : ℝ)
    have hY : evaluationMatrix (goePairedHermite m) y = M.submatrix id σ := rfl
    have hN : (Matrix.of fun i j => goeKernelSign (y i) (y j)) = N.submatrix σ σ := rfl
    have hc : c * c = 1 := by
      have h : (σ.sign : ℤ) * (σ.sign : ℤ) = 1 := by
        simpa only [Units.val_mul,Units.val_one] using congrArg (fun w : ℤˣ => (w : ℤ)) (Int.units_mul_self σ.sign)
      dsimp [c]
      exact_mod_cast h
    have hD : (evaluationMatrix (goePairedHermite m) y).det = c * M.det := by
      rw [hY, Matrix.det_permute']
    have hP : goePfaffian (Matrix.of fun i j => goeKernelSign (y i) (y j)) = c * goePfaffian N := by
      rw [hN]
      exact goePfaffian_submatrix_perm N σ
    have habs : |(evaluationMatrix (goePairedHermite m) y).det| = |M.det| := by
      rw [hY]
      exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) σ _
    have hn := det_pairedHermite_nonneg_of_strictMono m hSort
    have hs := sign_eq_goeCanonicalSign m hSort
    change M.det * goePfaffian N = _
    calc
      _ = (c * M.det) * (c * goePfaffian N) := by
        calc _ = (c * c) * (M.det * goePfaffian N) := by rw [hc,one_mul]
          _ = _ := by ring
      _ = _ := by
        rw [← hD,← hP,hs,← habs,abs_of_nonneg hn]
        ring
  · rw [det_evaluationMatrix_eq_zero_of_not_injective _ _ hx,zero_mul,abs_zero,mul_zero]

end LevyProbe
