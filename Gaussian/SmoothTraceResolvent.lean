module

public import Reduction.Contracts
import Reduction.Eigenvectors
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Finite matrix smoothness of the trace at nonreal spectral parameters. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private theorem contDiff_complex_matrix_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : X → Matrix ι ι ℂ)
    (hM : ∀ i j, ContDiff ℝ 1 (fun x => M x i j)) :
    ContDiff ℝ 1 (fun x => (M x).det) := by
  simp only [Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  have h := contDiff_prod (t := (Finset.univ : Finset ι)) fun i _ => hM (σ i) i
  have h' : ContDiff ℝ 1
      (fun x => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∏ i, M x (σ i) i) :=
    contDiff_const.mul h
  simpa only [Units.smul_def,zsmul_eq_mul] using h'

private theorem contDiff_shiftedMatrix_entry {n : ℕ} (E η : ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun x : UpperEntries n => shiftedMatrix x E η i j) := by
  let p : UpperIndex n := ⟨(min i j,max i j),(min_le_left _ _).trans (le_max_left _ _)⟩
  change ContDiff ℝ 1 (fun x : UpperEntries n => ((x p : ℝ) : ℂ) -
    (Matrix.diagonal (fun _ : Fin n => (E : ℂ)+(η : ℂ)*Complex.I)) i j)
  let P : UpperEntries n →L[ℝ] ℝ := ContinuousLinearMap.proj p
  exact (Complex.ofRealCLM.contDiff.comp P.contDiff).sub contDiff_const

/-- The resolvent entries are continuously differentiable in all real
upper entries at every nonzero spectral height. -/
theorem contDiff_resolventEntry {n : ℕ} (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    ContDiff ℝ 1 (fun x : UpperEntries n => resolventEntry x i j E η) := by
  let M := fun x : UpperEntries n => shiftedMatrix x E η
  let V : Fin n → ℂ := Pi.single i 1
  let P := fun x : UpperEntries n => (M x).updateRow j V
  have hM := contDiff_complex_matrix_det M (contDiff_shiftedMatrix_entry E η)
  have hP := contDiff_complex_matrix_det P (fun k l => by
    by_cases h : k = j
    · subst k
      simpa only [P,Matrix.updateRow_self] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : UpperEntries n => V l))
    · simpa only [P,Matrix.updateRow_ne h] using contDiff_shiftedMatrix_entry E η k l)
  have hne (x : UpperEntries n) : (M x).det ≠ 0 := by
    intro he
    have h := congrArg Matrix.det (shiftedMatrix_mul_resolvent x E η hη)
    change (shiftedMatrix x E η * Matrix.of (fun k l => resolventEntry x k l E η)).det =
      (1 : Matrix (Fin n) (Fin n) ℂ).det at h
    change (shiftedMatrix x E η).det = 0 at he
    rw [Matrix.det_mul,he,zero_mul,Matrix.det_one] at h
    exact zero_ne_one h
  have he (x : UpperEntries n) : resolventEntry x i j E η = ((M x).det)⁻¹*(P x).det := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
      (matrixOf_resolventEntry_eq_inv x E η hη)
    simpa only [M,P,V,Matrix.of_apply,Matrix.inv_def,Ring.inverse_eq_inv',
      Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply] using h
  simp_rw [he]
  exact (hM.inv hne).mul hP

/-- The normalized trace is continuously differentiable at every fixed
nonreal spectral parameter. -/
theorem contDiff_traceResolvent {n : ℕ} (E η : ℝ) (hη : η ≠ 0) :
    ContDiff ℝ 1 (fun x : UpperEntries n => traceResolvent x E η) := by
  unfold traceResolvent diagonalResolvent
  exact (ContDiff.sum (s := Finset.univ) fun i _ => contDiff_resolventEntry i i E η hη).div_const _

end LevyProbe
