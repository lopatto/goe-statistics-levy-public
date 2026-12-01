module

public import Gaussian.DysonOUForward
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Matrix.Frobenius

/-! The Gaussian deformation in standard Hilbert–Schmidt coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Rigidity
open scoped Matrix.Norms.Frobenius BigOperators

namespace LevyProbe

/-- Extract the real upper array from the real self-adjoint carrier. -/
def realHermUpperLinear (n : ℕ) : Herm ℝ n →L[ℝ] UpperEntries n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H k => H.coord (k.1.1,k.1.2,0)
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }

theorem realHermUpperLinear_eq_toPair {n : ℕ} (H : Herm ℝ n) :
    realHermUpperLinear n H = H.toPair := by
  funext k
  change H.coord (k.1.1,k.1.2,0) = _
  simp [Herm.toPair]

theorem realHermUpperLinear_ofPair {n : ℕ} (u : UpperEntries n) :
    realHermUpperLinear n (Herm.ofPair u) = u := by
  funext k
  change (Herm.ofPair u).coord (k.1.1,k.1.2,0) = u k
  have hK : Pair.mk' k.1.1 k.1.2 = k := by
    apply Subtype.ext
    simp [Pair.mk',k.2]
  simp [Herm.coord,Herm.ofPair,Rigidity.toMatrix,k.2,hK]

theorem symmetricFill_realHermUpperLinear {n : ℕ} (H : Herm ℝ n) :
    symmetricFill (realHermUpperLinear n H) = H.toMatrix := by
  have h := toMatrix_ofPair_real_eq_symmetricFill (realHermUpperLinear n H)
  rw [Herm.toMatrix_ofPair,realHermUpperLinear_eq_toPair] at h
  rw [realHermUpperLinear_eq_toPair]
  exact h.symm

/-- The matrix Frobenius norm agrees exactly with the norm of the
self-adjoint Gaussian carrier. -/
theorem norm_toMatrix_realHerm_eq {n : ℕ} (H : Herm ℝ n) :
    ‖H.toMatrix‖ = ‖H‖ := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [← Herm.norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]

/-- Apply the law of a standard Gaussian Hermitian carrier to the
manuscript's real symmetric start and GOE normalization. -/
def gaussianFromStandardHerm {n : ℕ} (u : UpperEntries n)
    (s : ℝ) (H : Herm ℝ n) : UpperEntries n :=
  u+(Real.sqrt s*Real.sqrt (2/(n : ℝ))) • realHermUpperLinear n H

theorem contDiff_gaussianFromStandardHerm {n : ℕ} (u : UpperEntries n) (s : ℝ) :
    ContDiff ℝ 1 (gaussianFromStandardHerm u s) := by
  let c := Real.sqrt s*Real.sqrt (2/(n : ℝ))
  let L : Herm ℝ n →L[ℝ] UpperEntries n := c • realHermUpperLinear n
  change ContDiff ℝ 1 (fun H => u+L H)
  exact contDiff_const.add L.contDiff

/-- The affine Gaussian coordinates describe the actual Gaussian-from-start
law, including the diagonal variance factor two. -/
theorem map_gaussianFromStandardHerm {n : ℕ} (u : UpperEntries n) (s : ℝ) :
    (stdGaussian (Herm ℝ n)).map (gaussianFromStandardHerm u s) = gaussianFrom u s := by
  let L := realHermUpperLinear n
  let F := fun w : UpperEntries n => fun p => u p+Real.sqrt s*w p
  have hL : Measurable L := L.continuous.measurable
  have hF : Measurable F := Measurable.of_eval fun _ => by fun_prop
  have hG : Measurable (fun H : Herm ℝ n => Real.sqrt (gaussVar ℝ n) • H) := by fun_prop
  have hGoE : (gaussH ℝ n).map L = goe n := by
    rw [← goe_map_ofPair_eq_gaussH,Measure.map_map hL (Herm.measurable_ofPair n)]
    have hId : L ∘ Herm.ofPair = id := funext realHermUpperLinear_ofPair
    rw [hId,Measure.map_id]
  change (stdGaussian (Herm ℝ n)).map (gaussianFromStandardHerm u s) = (goe n).map F
  rw [← hGoE,Measure.map_map hF hL,gaussH,gaussE,Measure.map_map (hF.comp hL) hG]
  congr 1
  funext H p
  change u p+Real.sqrt s*Real.sqrt (2/(n : ℝ))*L H p =
    u p+Real.sqrt s*L (Real.sqrt (gaussVar ℝ n) • H) p
  rw [L.map_smul,Pi.smul_apply,smul_eq_mul]
  simp only [gaussVar,betaF,CommSemiring.finrank_self,Nat.cast_one,one_mul]
  ring

/-- Hilbert–Schmidt distance after the exact GOE scaling. -/
theorem norm_symmetricFill_gaussianFromStandardHerm_sub {n : ℕ}
    (u : UpperEntries n) (s : ℝ) (A B : Herm ℝ n) :
    ‖symmetricFill (gaussianFromStandardHerm u s A)-
      symmetricFill (gaussianFromStandardHerm u s B)‖ =
      (Real.sqrt s*Real.sqrt (2/(n : ℝ)))*‖A-B‖ := by
  let L := realHermUpperLinear n
  let c := Real.sqrt s*Real.sqrt (2/(n : ℝ))
  have hEq :
      symmetricFill (gaussianFromStandardHerm u s A)-
      symmetricFill (gaussianFromStandardHerm u s B) =
        c • symmetricFill (L (A-B)) := by
    rw [L.map_sub]
    ext i j
    simp only [gaussianFromStandardHerm,symmetricFill,Matrix.sub_apply,Matrix.of_apply,
      Matrix.smul_apply,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    unfold L c
    ring
  rw [hEq,symmetricFill_realHermUpperLinear,norm_smul,norm_toMatrix_realHerm_eq,
    Real.norm_of_nonneg (by unfold c; positivity)]

end LevyProbe
