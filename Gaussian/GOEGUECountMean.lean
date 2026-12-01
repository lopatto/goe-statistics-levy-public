module

public import Gaussian.GOEGUECountExponential
public import Gaussian.GOEHermiteProjectionDiagonal
import Gaussian.GOEDecimationHalfLine
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The mean of each finite unitary counting statistic is its Hermite projection mass. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti
open scoped BigOperators Topology

namespace LevyProbe

/-- The exact unitary count mean is the trace of the restricted Gram matrix. -/
theorem integral_coordinateCount_gueOscillatorModel_eq_trace (n : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (∫ x : Fin n → ℝ, (coordinateCount s x : ℝ) ∂gueOscillatorModel n) =
      (hermiteRestrictionGram n s).trace := by
  let μ := gueOscillatorModel n
  let A := hermiteRestrictionGram n s
  let V := (A * (1 - A)).trace
  let g (x : Fin n → ℝ) := (coordinateCount s x : ℝ) - A.trace
  let c := ∫ x, g x ∂μ
  let f (t : ℝ) := Real.exp (V * t ^ 2) - 1 - t * c
  have hg : Integrable g μ :=
    integrable_coordinateCount_test μ hs measurable_id (fun j => (j : ℝ) - A.trace)
  have hExp (t : ℝ) (ht : |t| ≤ 1) : 1 + t * c ≤ Real.exp (V * t ^ 2) := by
    have hL : Integrable (fun x : Fin n → ℝ => 1 + t * g x) μ := (integrable_const (1 : ℝ)).add (hg.const_mul t)
    have hR : Integrable (fun x : Fin n → ℝ => Real.exp (t * g x)) μ :=
      integrable_coordinateCount_test μ hs measurable_id (fun j => Real.exp (t * ((j : ℝ) - A.trace)))
    have h := integral_mono hL hR (fun x => by simpa only [add_comm] using Real.add_one_le_exp (t * g x))
    change (∫ x, 1 + t * g x ∂μ) ≤ ∫ x, Real.exp (t * g x) ∂μ at h
    rw [integral_add (integrable_const (1 : ℝ)) (hg.const_mul t), integral_const_mul] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h.trans ((integral_exp_centered_coordinateCount_gueOscillatorModel_le n hs ht).trans_eq (by
      congr 1
      ring))
  have hMin : IsLocalMin f 0 := by
    have hNear : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hNear] with t ht
    change f 0 ≤ f t
    have h := hExp t (abs_le.mpr ht)
    dsimp only [f]
    norm_num
    linarith only [h]
  have hDeriv : HasDerivAt f (-c) 0 := by
    have hPow := (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul V).exp
    have hLin := (hasDerivAt_id (0 : ℝ)).mul_const c
    convert (hPow.sub_const 1).sub hLin using 1
    · rfl
    · norm_num
  have hzero : c = 0 := neg_eq_zero.mp (hMin.hasDerivAt_eq_zero hDeriv)
  have hCount : Integrable (fun x : Fin n → ℝ => (coordinateCount s x : ℝ)) μ :=
    integrable_coordinateCount_test μ hs measurable_id Nat.cast
  change (∫ x, (coordinateCount s x : ℝ) - A.trace ∂μ) = 0 at hzero
  rw [integral_sub hCount (integrable_const _), integral_const, probReal_univ, one_smul] at hzero
  exact sub_eq_zero.mp hzero

/-- The restriction trace is the mass of the Hermite projection diagonal on the counting set. -/
theorem trace_hermiteRestrictionGram_eq_integral_diagonal (n : ℕ) (s : Set ℝ) :
    (hermiteRestrictionGram n s).trace = ∫ x in s, hermiteProjectionDiagonal n x := by
  simp only [Matrix.trace, Matrix.diag, hermiteRestrictionGram, Matrix.of_apply,
    hermiteProjectionDiagonal, hermiteProjectionKernel]
  have hInt (i : Fin n) : Integrable (fun x => hermiteFunction i.val x * hermiteFunction i.val x)
      (volume.restrict s) := (integrable_hermiteFunction_mul i.val i.val).integrableOn
  rw [← integral_finsetSum Finset.univ (fun i _ => hInt i)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => Fin.sum_univ_eq_sum_range
    (fun i => hermiteFunction i x * hermiteFunction i x) n

/-- The exact counting expectation, expressed as an integral of the scalar GUE diagonal. -/
theorem integral_coordinateCount_gueOscillatorModel_eq_integral_diagonal (n : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (∫ x : Fin n → ℝ, (coordinateCount s x : ℝ) ∂gueOscillatorModel n) = ∫ x in s, hermiteProjectionDiagonal n x :=
  (integral_coordinateCount_gueOscillatorModel_eq_trace n hs).trans
    (trace_hermiteRestrictionGram_eq_integral_diagonal n s)

end LevyProbe
