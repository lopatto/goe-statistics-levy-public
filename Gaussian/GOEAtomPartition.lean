module

public import Gaussian.GOEAtomKernel
public import Gaussian.GOEAtomProduct
public import Gaussian.GOEAtomPartitionSign
public import Gaussian.GOEPfaffianSquaredIntegral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! Squared de Bruijn on the even GOE oscillator space with an arbitrary
finite atom insertion. The sign constant divides out of the partition ratio. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory TauCeti
open scoped BigOperators ENNReal NNReal Matrix

namespace LevyProbe

/-- The unnormalized positive Hermite partition integral in oscillator coordinates. -/
def goeAbsHermitePartition (n : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ x : Fin n → ℝ, |(hermiteEvaluationMatrix n x).det| ∂(Measure.pi fun _ => μ)

private theorem integral_abs_pairedHermite_eq_partition (m : ℕ) (μ : Measure ℝ) [SigmaFinite μ] :
    (∫ x : GOEPairedIndex m → ℝ, |(evaluationMatrix (goePairedHermite m) x).det|
      ∂(Measure.pi fun _ => μ)) = goeAbsHermitePartition (m * 2) μ := by
  let e := goePairedHermiteOrder m
  let ζ := MeasurableEquiv.piCongrLeft (fun _ : Fin (m * 2) => ℝ) e
  have hp : MeasurePreserving ζ (Measure.pi fun _ : GOEPairedIndex m => μ)
      (Measure.pi fun _ : Fin (m * 2) => μ) :=
    measurePreserving_piCongrLeft (μ := fun _ : Fin (m * 2) => μ) e
  have hMat (x : GOEPairedIndex m → ℝ) :
      evaluationMatrix (goePairedHermite m) x =
        (hermiteEvaluationMatrix (m * 2) (ζ x)).submatrix e e := by
    ext i j
    change hermiteFunction (e i) (x j) = hermiteFunction (e i) (ζ x (e j))
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  unfold goeAbsHermitePartition
  rw [← hp.integral_comp' (fun x => |(hermiteEvaluationMatrix (m * 2) x).det|)]
  apply integral_congr_ae
  filter_upwards with x
  rw [hMat,Matrix.det_submatrix_equiv_self]

private theorem integrable_hermiteFunction_goeAtomMeasure {k : ℕ}
    (a : Fin k → ℝ) (t : ℝ≥0) (p : ℕ) :
    Integrable (hermiteFunction p) (goeAtomMeasure a t) := by
  unfold goeAtomMeasure
  exact (integrable_hermiteFunction p).add_measure (integrable_finsetSum_measure.2 fun j _ =>
    (integrable_dirac (eNorm_lt_top : ‖hermiteFunction p (a j)‖ₑ < ∞)).smul_measure ENNReal.coe_ne_top)

private theorem integrable_goeAtomPairedSign_hermite {k : ℕ} (a : Fin k → ℝ) (t : ℝ≥0) (p q : ℕ) :
    Integrable (fun v : ℝ × ℝ => hermiteFunction p v.1 * hermiteFunction q v.2 * goeKernelSign v.1 v.2)
      ((goeAtomMeasure a t).prod (goeAtomMeasure a t)) := by
  have hH := (integrable_hermiteFunction_goeAtomMeasure a t p).mul_prod
    (integrable_hermiteFunction_goeAtomMeasure a t q)
  have hSign : Measurable (fun v : ℝ × ℝ => goeKernelSign v.1 v.2) := by
    unfold goeKernelSign
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const)
  refine (hH.norm.mul_const (1 / 2)).mono' (hH.aestronglyMeasurable.mul hSign.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold goeKernelSign
  rw [Real.norm_eq_abs]
  split_ifs <;> norm_num

private theorem hermiteGoEAtomPairedMoments {k : ℕ} (m : ℕ) (a : Fin k → ℝ) (t : ℝ≥0) :
    let μ := goeAtomMeasure a t
    (Matrix.of fun i j : GOEPairedIndex m =>
      ∫ v : ℝ × ℝ, goePairedHermite m i v.1 * goePairedHermite m j v.2 * goeKernelSign v.1 v.2
        ∂(μ.prod μ)) =
      (goeAtomHermiteSkewMoment (m * 2) a t).submatrix (goePairedHermiteOrder m) (goePairedHermiteOrder m) := by
  intro μ
  let e := goePairedHermiteOrder m
  ext i j
  change (∫ v : ℝ × ℝ, hermiteFunction (e i) v.1 * hermiteFunction (e j) v.2 * goeKernelSign v.1 v.2
    ∂(μ.prod μ)) = ∫ x, hermiteFunction (e i) x *
      (∫ y, goeKernelSign x y * hermiteFunction (e j) y ∂μ) ∂μ
  rw [integral_prod _ (integrable_goeAtomPairedSign_hermite a t (e i) (e j))]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

private theorem sq_goeAbsHermitePartition_times_sign {k : ℕ} (m : ℕ) (a : Fin k → ℝ) (t : ℝ≥0) :
    goePfaffian (goeCanonicalSign m) ^ 2 * (goeAbsHermitePartition (m * 2) (goeAtomMeasure a t)) ^ 2 =
      (((m * 2).factorial : ℕ) : ℝ) ^ 2 * (goeAtomHermiteSkewMoment (m * 2) a t).det := by
  have h := sq_integral_det_evaluationMatrix_mul_goePfaffian
    (μ := goeAtomMeasure a t) (goePairedHermite m) goeKernelSign goeKernelSign_swap
    (fun i j => integrable_goeAtomPairedSign_hermite a t (goePairedHermiteOrder m i) (goePairedHermiteOrder m j))
  simp_rw [det_pairedHermite_mul_goePfaffian_sign] at h
  rw [integral_const_mul, integral_abs_pairedHermite_eq_partition, mul_pow,
    hermiteGoEAtomPairedMoments, Matrix.det_submatrix_equiv_self] at h
  simpa only [GOEPairedIndex,Fintype.card_prod,Fintype.card_fin] using h

/-- `universalityperturbation2`: the positive Hermite partition ratio after
atom insertion is the square root of the ratio of skew determinants. -/
theorem sq_goeAbsHermitePartition_atom_ratio {k : ℕ} (m : ℕ) (a : Fin k → ℝ) (t : ℝ≥0) :
    (goeAbsHermitePartition (m * 2) (goeAtomMeasure a t) / goeAbsHermitePartition (m * 2) volume) ^ 2 =
      (goeAtomHermiteSkewMoment (m * 2) a t).det / (hermiteSkewMomentMatrix (m * 2)).det := by
  let C := goePfaffian (goeCanonicalSign m)
  let F : ℝ := (m * 2).factorial
  let Z (t : ℝ≥0) := goeAbsHermitePartition (m * 2) (goeAtomMeasure a t)
  let M (t : ℝ≥0) := goeAtomHermiteSkewMoment (m * 2) a t
  have hm : Even (m * 2) := ⟨m,by omega⟩
  have hV : goeAtomMeasure a 0 = volume := by simp [goeAtomMeasure]
  have hM : M 0 = hermiteSkewMomentMatrix (m * 2) := by
    unfold M
    rw [goeAtomHermiteSkewMoment_eq_update]
    have hQ : goeAtomUpdate a 0 = 0 := by
      unfold goeAtomUpdate
      simp
    simp [hQ]
  have hF : F ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hM₀ : (M 0).det ≠ 0 := by
    rw [hM]
    exact (Matrix.isUnit_det_of_right_inverse (hermiteSkewMomentMatrix_mul_derivative hm)).ne_zero
  have hEq (u : ℝ≥0) : C ^ 2 * (Z u) ^ 2 = F ^ 2 * (M u).det :=
    sq_goeAbsHermitePartition_times_sign m a u
  have hC : C ≠ 0 := by
    intro hz
    have h := hEq 0
    rw [hz,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] at h
    exact (mul_ne_zero (pow_ne_zero _ hF) hM₀) h.symm
  have hZ : Z 0 ≠ 0 := by
    intro hz
    have h := hEq 0
    rw [hz,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ hF) hM₀) h.symm
  have hZ₀ : Z 0 = goeAbsHermitePartition (m * 2) volume := by unfold Z; rw [hV]
  rw [← hZ₀,← hM,div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ hZ) hM₀).2
  apply mul_left_cancel₀ (pow_ne_zero 2 hC)
  calc
    _ = (C ^ 2 * Z t ^ 2) * (M 0).det := by ring
    _ = (M t).det * (F ^ 2 * (M 0).det) := by rw [hEq]; ring
    _ = _ := by rw [← hEq]; ring

end LevyProbe
