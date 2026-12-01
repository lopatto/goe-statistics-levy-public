module

public import Gaussian.GOE
public import Local.Resolvent
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-! Positive rescaling of the finite Gaussian model and its regularity rectangle. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace LevyProbe

private theorem symmetricFill_scale {n : ℕ} (x : UpperEntries n) (t : ℝ) :
    symmetricFill (t • x) = t • symmetricFill x := by
  ext i j
  rfl

/-- The variance time rescales by the square of the matrix factor. -/
theorem gaussianFrom_map_scale {n : ℕ} (x : UpperEntries n) {s t : ℝ}
    (ht : 0 ≤ t) :
    (gaussianFrom x s).map (fun y => t • y) = gaussianFrom (t • x) (t^2*s) := by
  unfold gaussianFrom
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext w a
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht]
  ring

/-- The scaled matrix resolvent has the reciprocal scalar factor. -/
theorem resolventEntry_scale {n : ℕ} (x : UpperEntries n) (i j : Fin n)
    (E η : ℝ) {t : ℝ} (ht : 0 < t) (hη : η ≠ 0) :
    resolventEntry (t • x) i j (t*E) (t*η) = (t : ℂ)⁻¹*resolventEntry x i j E η := by
  let B := complexifiedMatrix x - ((E : ℂ)+(η : ℂ)*Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hB : IsUnit B :=
    (complexifiedMatrix_isHermitian x).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa [Complex.mul_im] using hη)
  have hShift : complexifiedMatrix (t • x) -
      (((t*E : ℝ) : ℂ)+((t*η : ℝ) : ℂ)*Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (t : ℂ) • B := by
    have hX : complexifiedMatrix (t • x) = (t : ℂ) • complexifiedMatrix x := by
      unfold complexifiedMatrix
      rw [symmetricFill_scale]
      ext a b
      change ((t*symmetricFill x a b : ℝ) : ℂ) = (t : ℂ)*(symmetricFill x a b : ℂ)
      exact Complex.ofReal_mul t _
    rw [hX]
    unfold B
    rw [smul_sub,smul_smul]
    push_cast
    rw [mul_add,mul_assoc]
  rw [resolventEntry_eq_inv_sub_scalar _ i j _ _ (mul_ne_zero ht.ne' hη),
    resolventEntry_eq_inv_sub_scalar x i j E η hη,hShift]
  let a : ℂˣ := Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne')
  have hRes : ((t : ℂ) • B)⁻¹ = (t : ℂ)⁻¹ • B⁻¹ := by
    have he := Matrix.inv_smul' B a ((Matrix.isUnit_iff_isUnit_det _).mp hB)
    exact he
  rw [hRes]
  rfl

/-- Rescaling the normalized trace introduces the same reciprocal factor. -/
theorem traceResolvent_scale {n : ℕ} (x : UpperEntries n) (E η : ℝ)
    {t : ℝ} (ht : 0 < t) (hη : η ≠ 0) :
    traceResolvent (t • x) (t*E) (t*η) = (t : ℂ)⁻¹*traceResolvent x E η := by
  unfold traceResolvent diagonalResolvent
  simp_rw [resolventEntry_scale x _ _ E η ht hη]
  rw [← Finset.mul_sum]
  ring

/-- Restrict the energy range and normalize a regular start by a positive factor. -/
theorem regularAt_scale_restrict {n : ℕ} (x : UpperEntries n) {E₀ r E₁ R η₀ high A B t : ℝ}
    (h : RegularAt x E₀ r η₀ high A) (ht : 0 < t) (hB : 1 < B)
    (hEnergy : Icc (E₁-R) (E₁+R) ⊆ Icc (E₀-r) (E₀+r))
    (hLower : 1/B ≤ (1/A)/t) (hUpper : A/t ≤ B)
    (hNorm : t*‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ ≤
      Real.rpow n B) :
    RegularAt (t • x) (t*E₁) (t*R) (t*η₀) (t*high) B := by
  refine ⟨hB,?_,?_⟩
  · rw [symmetricFill_scale,Matrix.l2_opNorm_toEuclideanCLM, norm_smul,Real.norm_of_nonneg ht.le,
      ← Matrix.l2_opNorm_toEuclideanCLM]
    exact hNorm
  · intro E η hIn
    let e := E/t
    let v := η/t
    have he : e ∈ Icc (E₁-R) (E₁+R) := by
      refine ⟨(le_div_iff₀ ht).2 ?_,(div_le_iff₀ ht).2 ?_⟩
      · calc
          _ = t*E₁-t*R := by ring
          _ ≤ _ := hIn.1.1
      · calc
          _ ≤ t*E₁+t*R := hIn.1.2
          _ = _ := by ring
    have hv : 0 < v := div_pos hIn.2.1 ht
    have hb := h.2.2 e v ⟨hEnergy he,hv,(le_div_iff₀ ht).2 (by
      simpa only [mul_comm] using hIn.2.2.1),
      (div_le_iff₀ ht).2 (by simpa only [mul_comm] using hIn.2.2.2)⟩
    have hEq : (traceResolvent (t • x) E η).im = (traceResolvent x e v).im/t := by
      have heq := traceResolvent_scale x e v ht hv.ne'
      have hE : t*e = E := by unfold e; field_simp [ht.ne']
      have hη : t*v = η := by unfold v; field_simp [ht.ne']
      rw [hE,hη] at heq
      rw [heq,← Complex.ofReal_inv,Complex.im_ofReal_mul]
      ring
    rw [hEq]
    exact ⟨hLower.trans_lt (div_lt_div_of_pos_right hb.1 ht),
      (div_le_div_of_nonneg_right hb.2 ht.le).trans hUpper⟩

end LevyProbe
