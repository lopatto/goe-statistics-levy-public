module

public import Gaussian.GOEOddHermiteMoment
public import Gaussian.GOEHermiteOddAugmentation
import Gaussian.GOEPfaffianSquaredIntegral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! De Bruijn's integral on the augmented oscillator line yields the
exact normalized odd GOE partition determinant. -/

@[expose] public section

noncomputable section

open Equiv Matrix MeasureTheory TauCeti
open scoped BigOperators ENNReal Matrix NNReal

namespace LevyProbe

/-- The original even modes precede the last real mode and added point. -/
def goeOddHermiteOrder (p : ℕ) : (Fin p ⊕ Fin 2) ≃ Fin (p + 2) :=
  finSumFinEquiv

/-- At Lebesgue measure the extended skew moments coincide with the
odd augmented matrix after reindexing the final two coordinates. -/
theorem goeExtendedSkewMoment_volume_eq_augmented {p : ℕ} (hp : Even p) :
    (goeExtendedSkewMoment (p + 1) volume).submatrix (goeOddHermiteOrder p) (goeOddHermiteOrder p) =
      oddHermiteAugmentedSkewMoment p := by
  have hInt (i : Fin (p + 1)) : Integrable (hermiteFunction i) := integrable_hermiteFunction i
  have hCross (i : Fin p) :
      goeExtendedSkewMoment (p + 1) volume i.castSucc.castSucc (Fin.last p).castSucc = 0 := by
    rw [goeExtendedSkewMoment_castSucc_castSucc (p + 1) volume hInt]
    exact integral_hermite_mul_signPrimitive_eq_zero_of_even hp i i.isLt
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j)
  · change goeExtendedSkewMoment (p + 1) volume i.castSucc.castSucc j.castSucc.castSucc =
      hermiteSkewMomentMatrix p i j
    rw [goeExtendedSkewMoment_castSucc_castSucc (p + 1) volume hInt]
    rfl
  · fin_cases j
    · change goeExtendedSkewMoment (p + 1) volume i.castSucc.castSucc (Fin.last p).castSucc = 0
      exact hCross i
    · change goeExtendedSkewMoment (p + 1) volume i.castSucc.castSucc (Fin.last (p + 1)) =
        ∫ x, hermiteFunction i x
      exact goeExtendedSkewMoment_castSucc_last (p + 1) volume hInt i.castSucc
  · fin_cases i
    · change goeExtendedSkewMoment (p + 1) volume (Fin.last p).castSucc j.castSucc.castSucc = -0
      rw [goeExtendedSkewMoment_swap (p + 1) volume j.castSucc.castSucc (Fin.last p).castSucc, hCross]
    · change goeExtendedSkewMoment (p + 1) volume (Fin.last (p + 1)) j.castSucc.castSucc =
        -(∫ x, hermiteFunction j x)
      exact goeExtendedSkewMoment_last_castSucc (p + 1) volume hInt j.castSucc
  · fin_cases i <;> fin_cases j
    · change goeExtendedSkewMoment (p + 1) volume (Fin.last p).castSucc (Fin.last p).castSucc = 0
      exact goeExtendedSkewMoment_diag _ _ _
    · change goeExtendedSkewMoment (p + 1) volume (Fin.last p).castSucc (Fin.last (p + 1)) =
        ∫ x, hermiteFunction p x
      exact goeExtendedSkewMoment_castSucc_last (p + 1) volume hInt (Fin.last p)
    · change goeExtendedSkewMoment (p + 1) volume (Fin.last (p + 1)) (Fin.last p).castSucc =
        -(∫ x, hermiteFunction p x)
      exact goeExtendedSkewMoment_last_castSucc (p + 1) volume hInt (Fin.last p)
    · change goeExtendedSkewMoment (p + 1) volume (Fin.last (p + 1)) (Fin.last (p + 1)) = 0
      exact goeExtendedSkewMoment_diag _ _ _

private theorem integral_abs_evaluationMatrix_reindex {m n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (e : GOEPairedIndex m ≃ Fin n) (f : Fin n → X → ℝ) :
    (∫ x : GOEPairedIndex m → X, |(evaluationMatrix (fun i => f (e i)) x).det|
      ∂(Measure.pi fun _ => μ)) =
      ∫ x : Fin n → X, |(evaluationMatrix f x).det| ∂(Measure.pi fun _ => μ) := by
  let ζ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) e
  have hp : MeasurePreserving ζ (Measure.pi fun _ : GOEPairedIndex m => μ)
      (Measure.pi fun _ : Fin n => μ) :=
    measurePreserving_piCongrLeft (μ := fun _ : Fin n => μ) e
  have hMat (x : GOEPairedIndex m → X) :
      evaluationMatrix (fun i => f (e i)) x = (evaluationMatrix f (ζ x)).submatrix e e := by
    ext i j
    change f (e i) (x j) = f (e i) (ζ x (e j))
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rw [← hp.integral_comp' (fun x => |(evaluationMatrix f x).det|)]
  apply integral_congr_ae
  filter_upwards with x
  rw [hMat, Matrix.det_submatrix_equiv_self]

private theorem sq_goeExtendedHermitePartition_times_sign (p m : ℕ) (hm : m * 2 = p + 2)
    (μ : Measure ℝ) [SigmaFinite μ] (hI : ∀ i : Fin (p + 1), Integrable (hermiteFunction i) μ) :
    ((-goePfaffian (goeCanonicalSign m)) * ((p + 2 : ℕ) : ℝ) * 2) ^ 2 *
      goeAbsHermitePartition (p + 1) μ ^ 2 =
      (((p + 2).factorial : ℕ) : ℝ) ^ 2 * (goeExtendedSkewMoment (p + 1) μ).det := by
  let e := (goePairedHermiteOrder m).trans (finCongr hm)
  let f := fun i => goeExtendedHermite (p + 1) (e i)
  have hSize : Fintype.card (GOEPairedIndex m) = p + 2 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e)
  have hSign (x : GOEPairedIndex m → WithTop ℝ)
      (hx : StrictMono (x ∘ (goePairedHermiteOrder m).symm)) :
      (evaluationMatrix f x).det = (-1) * |(evaluationMatrix f x).det| := by
    let y := x ∘ e.symm
    have hy : StrictMono y := by
      change StrictMono ((x ∘ (goePairedHermiteOrder m).symm) ∘ (finCongr hm).symm)
      exact hx.comp (fun i j hij => hij)
    have hMat : evaluationMatrix f x = (evaluationMatrix (goeExtendedHermite (p + 1)) y).submatrix e e := by
      ext i j
      simp [f, y, evaluationMatrix]
    rw [hMat, Matrix.det_submatrix_equiv_self, abs_of_nonpos (det_goeExtendedHermite_nonpos_of_strictMono _ hy)]
    ring
  have h := sq_integral_det_evaluationMatrix_mul_goePfaffian
    (μ := goeExtendedMeasure μ) f goeOrderSign goeOrderSign_swap
    (fun i j => integrable_goeExtendedPairMoment _ μ hI (e i) (e j))
  simp_rw [det_mul_goePfaffian_orderSign m f (-1) hSign] at h
  rw [integral_const_mul, integral_abs_evaluationMatrix_reindex _ e (goeExtendedHermite (p + 1))] at h
  change (((-1) * goePfaffian (goeCanonicalSign m)) *
    ∫ x, goeExtendedHermiteWeight (p + 1) x ∂Measure.pi (fun _ => goeExtendedMeasure μ)) ^ 2 =
      ((Fintype.card (GOEPairedIndex m)).factorial : ℝ) ^ 2 *
        ((goeExtendedSkewMoment (p + 1) μ).submatrix e e).det at h
  rw [integral_goeExtendedHermiteWeight (p + 1) μ hI, hSize, Matrix.det_submatrix_equiv_self] at h
  rw [← h]
  push_cast
  ring

/-- `universalityperturbation2`: for odd GOE, the square of the ratio of the
perturbed and continuous Hermite partitions equals the ratio of the
corresponding augmented skew determinants. -/
theorem sq_goeAbsHermitePartition_odd_atom_ratio {p k : ℕ} (hp : Even p)
    (a : Fin k → ℝ) (t : ℝ≥0) :
    (goeAbsHermitePartition (p + 1) (goeAtomMeasure a t) / goeAbsHermitePartition (p + 1) volume) ^ 2 =
      (goeExtendedSkewMoment (p + 1) (goeAtomMeasure a t)).det /
        (goeExtendedSkewMoment (p + 1) volume).det := by
  obtain ⟨m, hm⟩ := hp
  let r := m + 1
  have hr : r * 2 = p + 2 := by dsimp [r]; omega
  let F : ℝ := (p + 2).factorial
  let C : ℝ := (-goePfaffian (goeCanonicalSign r)) * ((p + 2 : ℕ) : ℝ) * 2
  let Z (μ : Measure ℝ) := goeAbsHermitePartition (p + 1) μ
  let M (μ : Measure ℝ) := goeExtendedSkewMoment (p + 1) μ
  have hInt (i : Fin (p + 1)) : Integrable (hermiteFunction i) (goeAtomMeasure a t) := by
    unfold goeAtomMeasure
    exact (integrable_hermiteFunction i).add_measure (integrable_finsetSum_measure.2 fun j _ =>
      (integrable_dirac (eNorm_lt_top : ‖hermiteFunction i (a j)‖ₑ < ∞)).smul_measure ENNReal.coe_ne_top)
  have hAtomEq : C ^ 2 * (Z (goeAtomMeasure a t)) ^ 2 = F ^ 2 * (M (goeAtomMeasure a t)).det :=
    sq_goeExtendedHermitePartition_times_sign p r hr _ hInt
  have hVolEq : C ^ 2 * (Z volume) ^ 2 = F ^ 2 * (M volume).det :=
    sq_goeExtendedHermitePartition_times_sign p r hr _ fun i => integrable_hermiteFunction i
  have hDet₀ : (M volume).det ≠ 0 := by
    have h := congrArg Matrix.det (goeExtendedSkewMoment_volume_eq_augmented (p := p) ⟨m, hm⟩)
    rw [Matrix.det_submatrix_equiv_self] at h
    change (M volume).det = _ at h
    rw [h, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_oddHermiteAugmentedSkewMoment ⟨m, hm⟩
  have hC : C ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hVolEq
    exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hDet₀) hVolEq.symm
  have hZ : Z volume ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hVolEq
    exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hDet₀) hVolEq.symm
  change (Z (goeAtomMeasure a t) / Z volume) ^ 2 = (M (goeAtomMeasure a t)).det / (M volume).det
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ hZ) hDet₀).2
  apply mul_left_cancel₀ (pow_ne_zero 2 hC)
  calc
    _ = (C ^ 2 * (Z (goeAtomMeasure a t)) ^ 2) * (M volume).det := by ring
    _ = (M (goeAtomMeasure a t)).det * (F ^ 2 * (M volume).det) := by rw [hAtomEq]; ring
    _ = _ := by rw [← hVolEq]; ring

end LevyProbe
