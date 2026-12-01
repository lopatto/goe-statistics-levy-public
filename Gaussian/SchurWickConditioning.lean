module

public import Gaussian.SchurWickRow
public import Gaussian.SchurFluctuation
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact second moment of a centered deformation row with coefficients
frozen by deleting that row. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LevyProbe

private theorem measurable_squaredCenteredRow {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (A : Ω → Matrix J J ℂ) (r : Ω → J → ℝ) (a : ℝ)
    (hA : ∀ j k, Measurable (fun x => A x j k)) (hr : ∀ j, Measurable (fun x => r x j)) :
    Measurable (fun x => ‖realRowQuadraticForm (A x) (r x) - (a:ℂ)*(A x).trace‖^2) := by
  have hR (j : J) : Measurable (fun x => (r x j : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hr j)
  have hT : Measurable (fun x => (A x).trace) := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ fun j _ => hA j j
  have hQ : Measurable (fun x => realRowQuadraticForm (A x) (r x)) := by
    unfold realRowQuadraticForm dotProduct Matrix.mulVec
    exact Finset.measurable_fun_sum _ fun j _ => (hR j).mul
      (Finset.measurable_fun_sum _ fun k _ => (hA j k).mul (hR k))
  exact (hQ.sub (hT.const_mul _)).norm.pow_const _

private theorem realRowQuadraticForm_mul_common {J : Type*} [Fintype J]
    (A : Matrix J J ℂ) (d : ℝ) (r : J → ℝ) :
    realRowQuadraticForm A (fun j => d*r j) =
      ((d^2 : ℝ) : ℂ)*realRowQuadraticForm A r := by
  simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Complex.ofReal_pow,Complex.ofReal_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- In a real Gaussian deformation of a diagonal matrix, the exact row
quadratic variance is twice the variance-squared weighted squared Frobenius
norm of the symmetric minor-dependent coefficient. -/
theorem integral_norm_sq_gaussianMinorRowCentered_eq_frobenius {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s)
    (A : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
    (hA : ∀ j k, Measurable (fun y => A y j k)) (hSym : ∀ y j k, A y j k = A y k j) :
    let a := s/(n : ℝ)
    let C := fun y => A (zeroSites y {i})
    let F := fun y => ‖realRowQuadraticForm (C y) (fun j => symmetricFill y i j) -
      (a:ℂ)*(C y).trace‖^2
    Integrable F (gaussianFrom u s) →
      (∫ y, F y ∂(gaussianFrom u s)) =
        2*a^2*(∫ y, ∑ j, ∑ k, ‖C y j k‖^2 ∂(gaussianFrom u s)) := by
  intro a C F hInt
  let J := {j : Fin n // j ≠ i}
  let M := {q : UpperIndex n // ¬ IncidentTo i q} → ℝ
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let R := Measure.pi fun _ : J => gaussianReal 0 1
  let Q := Measure.pi fun _ : {q : UpperIndex n // ¬ IncidentTo i q} => gaussianReal 0 1
  let μ := gaussianFrom u s
  let g := gaussianFromStandardUpper u s
  let d := Real.sqrt s*(Real.sqrt n)⁻¹
  let f (m : M) := paddedCavityMinor i (fun q => u q + Real.sqrt s * ((Real.sqrt n)⁻¹ *
    ((if q.val.val.1 = q.val.val.2 then Real.sqrt 2 else 1) * m q)))
  let H (v : (J → ℝ) × M) :=
    a^2*‖realRowQuadraticForm (A (f v.2)) v.1 - (A (f v.2)).trace‖^2
  let K (y : UpperEntries n) := ∑ j, ∑ k, ‖A y j k‖^2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd : d^2 = a := by
    unfold d a
    rw [mul_pow,inv_pow,Real.sq_sqrt hs,Real.sq_sqrt hn.le,div_eq_mul_inv]
  have ha : 0 ≤ a := div_nonneg hs hn.le
  have hf : Measurable f := (measurable_paddedCavityMinor i).comp (.of_eval fun _ => by fun_prop)
  have hH : Measurable H := by
    apply Measurable.const_mul (c := a^2)
    simpa only [Complex.ofReal_one,one_mul] using (measurable_squaredCenteredRow
      (fun v : (J → ℝ) × M => A (f v.2)) (fun v => v.1) 1
      (fun j k => (hA j k).comp (hf.comp measurable_snd))
      (fun j => (measurable_pi_apply j).comp measurable_fst))
  have hK : Measurable K := Finset.measurable_fun_sum _ fun j _ =>
    Finset.measurable_fun_sum _ fun k _ => (hA j k).norm.pow_const _
  have hM : MeasurePreserving g P μ :=
    ⟨measurable_gaussianFromStandardUpper u s,map_gaussianFromStandardUpper u s⟩
  have hSplit : MeasurePreserving (cavitySplit i) P (R.prod Q) :=
    measurePreserving_cavitySplit i (gaussianReal 0 1)
  have hfSplit (x : UpperEntries n) : f (cavitySplit i x).2 = zeroSites (g x) {i} :=
    paddedCavityMinor_cavitySplit i (g x)
  have hRow (x : UpperEntries n) (j : J) : symmetricFill (g x) i j = d*(cavitySplit i x).1 j := by
    let b := rowUpperIndex i j.val
    have hb : b.val.1 ≠ b.val.2 := by
      rcases le_total i j.val with h | h
      · simpa only [b,rowUpperIndex,min_eq_left h,max_eq_right h] using Ne.symm j.property
      · simpa only [b,rowUpperIndex,min_eq_right h,max_eq_left h] using j.property
    have hbu : u b = 0 := hu i j.val (Ne.symm j.property)
    change gaussianFromStandardUpper u s x b = _*x b
    unfold gaussianFromStandardUpper d
    rw [hbu,ite_eq_right hb,one_mul,zero_add,mul_assoc]
  have hEq (x : UpperEntries n) : F (g x) = H (cavitySplit i x) := by
    dsimp only [F,C,H]
    rw [hfSplit,show (fun j : J => symmetricFill (g x) i j) = fun j => d*(cavitySplit i x).1 j
      from funext (hRow x),realRowQuadraticForm_mul_common,hd,← mul_sub,norm_mul,
      Complex.norm_of_nonneg ha,mul_pow]
  have hI : Integrable H (R.prod Q) := by
    refine (hSplit.integrable_comp hH.aestronglyMeasurable).mp ?_
    change Integrable (fun x => H (cavitySplit i x)) P
    simp_rw [← hEq]
    exact hM.integrable_comp_of_integrable hInt
  have hTransport (U : UpperEntries n → ℝ) (hU : AEStronglyMeasurable U μ) :
      (∫ y, U y ∂μ) = ∫ x, U (g x) ∂P := by
    rw [← hM.map_eq] at hU ⊢
    exact integral_map hM.measurable.aemeasurable hU
  have hProduct (U : (J → ℝ) × M → ℝ) (hU : Measurable U) :
      (∫ x, U (cavitySplit i x) ∂P) = ∫ v, U v ∂(R.prod Q) := by
    rw [← hSplit.map_eq,integral_map hSplit.measurable.aemeasurable hU.aestronglyMeasurable]
  have hHK (m : M) : (∫ x, H (x,m) ∂R) = 2*a^2*K (f m) := by
    change (∫ x, a^2*‖realRowQuadraticForm (A (f m)) x - (A (f m)).trace‖^2 ∂R) = _
    rw [integral_const_mul,(integral_norm_sq_centeredGaussianRow_eq_frobenius
      (A (f m)) (hSym (f m))).2]
    unfold K
    ring
  have hMinor : (∫ m, K (f m) ∂Q) = ∫ y, K (zeroSites y {i}) ∂μ := by
    rw [hTransport (fun y => K (zeroSites y {i})) (hK.comp (measurable_zeroSites {i})).aestronglyMeasurable]
    simp_rw [← hfSplit]
    rw [hProduct (fun v => K (f v.2)) (hK.comp (hf.comp measurable_snd)),integral_fun_snd (μ := R) (ν := Q) (fun m => K (f m))]
    simp
  change (∫ y, F y ∂μ) = 2*a^2*(∫ y, K (zeroSites y {i}) ∂μ)
  rw [hTransport F hInt.aestronglyMeasurable]
  simp_rw [hEq]
  rw [hProduct H hH,integral_prod_symm H hI]
  simp_rw [hHK]
  rw [integral_const_mul,hMinor]

/-- Masked resolvents are complex symmetric, including all zero-padded entries. -/
theorem excludedSchurCoefficient_symmetric {n : ℕ}
    (y : UpperEntries n) (i : Fin n) (S : Finset (Fin n)) (E η : ℝ)
    (j k : {t : Fin n // t ≠ i}) :
    excludedSchurCoefficient y i S E η j k = excludedSchurCoefficient y i S E η k j := by
  unfold excludedSchurCoefficient
  simp only [Matrix.of_apply]
  by_cases h : j.val ∈ S ∨ k.val ∈ S
  · simp [h,or_comm]
  · rw [ite_eq_right h,ite_eq_right (by simpa only [or_comm] using h)]
    exact resolventEntry_symmetric _ _ _ E η

/-- Zeroing an already excluded row has no further effect on its masked
resolvent coefficient. -/
theorem excludedSchurCoefficient_zeroRow {n : ℕ}
    (y : UpperEntries n) (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) :
    excludedSchurCoefficient (zeroSites y {i}) i S E η = excludedSchurCoefficient y i S E η := by
  have hZero : zeroSites (zeroSites y {i}) (insert i S) = zeroSites y (insert i S) := by
    funext q
    unfold zeroSites
    by_cases h : q.val.1 ∈ insert i S ∨ q.val.2 ∈ insert i S
    · simp only [ite_eq_left h]
    · have hSub : ({i} : Finset (Fin n)) ⊆ insert i S :=
        Finset.singleton_subset_iff.2 (Finset.mem_insert_self ..)
      have hf : ¬ (q.val.1 ∈ ({i} : Finset (Fin n)) ∨ q.val.2 ∈ ({i} : Finset (Fin n))) :=
        fun hh => h (hh.imp (fun hx => hSub hx) (fun hx => hSub hx))
      simp only [ite_eq_right h,ite_eq_right hf]
  simp only [excludedSchurCoefficient,hZero]

end LevyProbe
