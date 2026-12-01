module

public import Gaussian.QuadraticTraceConcentration
public import Gaussian.LinearRowConcentration
public import Gaussian.GOE
public import Local.CavityProduct
import Local.ConditionalProduct
import Mathlib.MeasureTheory.Integral.Prod

/-! Condition a row of the actual real Gaussian deformation on its active minor. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators

namespace LevyProbe

/-- `vmatrix`: the deformed Gaussian array as a function of independent standard coordinates. -/
def gaussianFromStandardUpper {n : ℕ} (u : UpperEntries n) (s : ℝ)
    (g : UpperEntries n) : UpperEntries n :=
  fun j => u j + Real.sqrt s * ((Real.sqrt n)⁻¹ *
    ((if j.val.1 = j.val.2 then Real.sqrt 2 else 1) * g j))

theorem measurable_gaussianFromStandardUpper {n : ℕ} (u : UpperEntries n) (s : ℝ) :
    Measurable (gaussianFromStandardUpper u s) := by
  unfold gaussianFromStandardUpper
  exact Measurable.of_eval fun _ => by fun_prop

theorem map_gaussianFromStandardUpper {n : ℕ} (u : UpperEntries n) (s : ℝ) :
    (Measure.pi (fun _ : UpperIndex n => gaussianReal 0 1)).map
      (gaussianFromStandardUpper u s) = gaussianFrom u s := by
  unfold gaussianFrom
  rw [goe_eq_map_standardGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem gaussianFromStandardUpper_offDiagonal {n : ℕ} (u g : UpperEntries n)
    (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0) (s : ℝ)
    (i : Fin n) (j : {a : Fin n // a ≠ i}) :
    symmetricFill (gaussianFromStandardUpper u s g) i j =
      (Real.sqrt s*(Real.sqrt n)⁻¹)*symmetricFill g i j := by
  let a := rowUpperIndex i j.val
  have haj : a.val.1 ≠ a.val.2 := by
    rcases le_total i j.val with h | h
    · simpa only [a,rowUpperIndex,min_eq_left h,max_eq_right h] using Ne.symm j.property
    · simpa only [a,rowUpperIndex,min_eq_right h,max_eq_left h] using j.property
  have ha : u a = 0 := hu i j.val (Ne.symm j.property)
  change gaussianFromStandardUpper u s g a = _*g a
  unfold gaussianFromStandardUpper
  rw [ha,ite_eq_right haj,one_mul,zero_add,mul_assoc]

private theorem realRowQuadraticForm_scale {J : Type*} [Fintype J] (A : Matrix J J ℂ)
    (d : ℝ) (g : J → ℝ) :
    realRowQuadraticForm A (fun j => d*g j) =
      ((d^2 : ℝ) : ℂ)*realRowQuadraticForm A g := by
  simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Complex.ofReal_pow,Complex.ofReal_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem measurable_minorEntry {n : ℕ} (i : Fin n)
    (j k : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : η ≠ 0) :
    Measurable (fun x : UpperEntries n => minorResolvent x i E η j k) := by
  simp_rw [minorResolvent_apply_eq_padded _ i j k E η hη]
  exact (continuous_resolventEntry j.val k.val E η hη).measurable.comp (measurable_zeroSites {i})

private theorem measurable_realRowQuadraticForm {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (A : Ω → Matrix J J ℂ) (x : Ω → J → ℝ)
    (hA : ∀ j k, Measurable (fun w => A w j k)) (hx : ∀ j, Measurable (fun w => x w j)) :
    Measurable (fun w => realRowQuadraticForm (A w) (x w)) := by
  unfold realRowQuadraticForm dotProduct Matrix.mulVec
  have hX (j : J) : Measurable (fun w => (x w j : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hx j)
  exact Finset.measurable_fun_sum _ fun j _ => (hX j).mul
    (Finset.measurable_fun_sum _ fun k _ => (hA j k).mul (hX k))


private theorem measurableSet_gaussianQuadraticTraceDeviation {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] (A : Ω → Matrix J J ℂ) (x : Ω → J → ℝ)
    (hA : ∀ j k, Measurable (fun w => A w j k)) (hx : ∀ j, Measurable (fun w => x w j))
    (c : ℝ) (b : ℂ) :
    MeasurableSet {w | c*Real.sqrt (∑ j, ∑ k, ‖A w j k‖^2) <
      ‖realRowQuadraticForm (A w) (x w)-b*(A w).trace‖} := by
  have hSq : Measurable (fun w => ∑ j, ∑ k, ‖A w j k‖^2) :=
    Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ => (hA j k).norm.pow_const 2
  have hTr : Measurable (fun w => (A w).trace) := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ fun j _ => hA j j
  have hQ := measurable_realRowQuadraticForm A x hA hx
  exact measurableSet_lt ((Real.continuous_sqrt.measurable.comp hSq).const_mul c)
    (hQ.sub (hTr.const_mul b)).norm

/-- The removed-row Gaussian form depends on the complementary entries only
through the actual minor. Its error is centered at variance times the unnormalized
minor trace, with the exact dimension scaling from the full GOE. -/
theorem measureReal_gaussianFrom_minorRow_quadraticTrace_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) {s : ℝ} (hs : 0 < s) (E η : ℝ) (hη : η ≠ 0) (L : ℝ) (hL : 1 ≤ L) :
    (gaussianFrom u s).real {y |
      let A := minorResolvent y i E η
      let Q := realRowQuadraticForm A (fun j => symmetricFill y i j)
      s/(n : ℝ)*(200000*L^2*Real.sqrt (∑ j, ∑ k, ‖A j k‖^2)) <
        ‖Q - ((s/(n : ℝ) : ℝ) : ℂ)*A.trace‖} ≤ 2*Real.exp (-L^2) := by
  let J := {a : Fin n // a ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ
  let r := s/(n : ℝ)
  let d := Real.sqrt s*(Real.sqrt n)⁻¹
  let g := gaussianFromStandardUpper u s
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let R := Measure.pi fun _ : J => gaussianReal 0 1
  let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => gaussianReal 0 1
  let f (m : M) := paddedCavityMinor i (fun a => u a + Real.sqrt s * ((Real.sqrt n)⁻¹ *
    ((if a.val.val.1 = a.val.val.2 then Real.sqrt 2 else 1) * m a)))
  let A (m : M) := minorResolvent (f m) i E η
  let U (y : UpperEntries n) := minorResolvent y i E η
  let F (B : Matrix J J ℂ) := 200000*L^2*Real.sqrt (∑ j, ∑ k, ‖B j k‖^2)
  let S : Set (UpperEntries n) := {y | r*F (U y) <
    ‖realRowQuadraticForm (U y) (fun j => symmetricFill y i j) - (r : ℂ)*(U y).trace‖}
  let T : Set ((J → ℝ) × M) := {v | F (A v.2) < ‖realRowQuadraticForm (A v.2) v.1 - (A v.2).trace‖}
  have hUm (j k : J) : Measurable (fun y => U y j k) := measurable_minorEntry i j k E η hη
  have hFm : Measurable f := (measurable_paddedCavityMinor i).comp (.of_eval fun _ => by fun_prop)
  have hAm (j k : J) : Measurable (fun m => A m j k) := (hUm j k).comp hFm
  have hS : MeasurableSet S := by
    have h := measurableSet_gaussianQuadraticTraceDeviation U (fun y (j : J) => symmetricFill y i j)
      hUm (fun j => measurable_pi_apply (rowUpperIndex i j.val)) (r*(200000*L^2)) (r : ℂ)
    simpa only [S,F,mul_assoc] using h
  have hB (j k : J) : Measurable (fun v : (J → ℝ) × M => A v.2 j k) :=
    (hAm j k).comp measurable_snd
  have hT : MeasurableSet T := by
    have h := measurableSet_gaussianQuadraticTraceDeviation
      (fun v : (J → ℝ) × M => A v.2) Prod.fst hB
      (fun j => (measurable_pi_apply j).comp measurable_fst) (200000*L^2) 1
    simpa only [T,F,one_mul] using h
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hr : 0 < r := div_pos hs hn
  have hd : d^2 = r := by
    unfold d r
    rw [mul_pow,inv_pow,Real.sq_sqrt hs.le,Real.sq_sqrt hn.le,div_eq_mul_inv]
  have hA (x : UpperEntries n) : A (cavitySplit i x).2 = U (g x) :=
    minorResolvent_paddedCavityMinor_cavitySplit i (g x) E η
  have hEvent : g ⁻¹' S = cavitySplit i ⁻¹' T := by
    ext x
    change r*F (U (g x)) <
      ‖realRowQuadraticForm (U (g x)) (fun j => symmetricFill (g x) i j) - (r : ℂ)*(U (g x)).trace‖ ↔
      F (A (cavitySplit i x).2) <
        ‖realRowQuadraticForm (A (cavitySplit i x).2) (cavitySplit i x).1 - (A (cavitySplit i x).2).trace‖
    have hx : (fun j : J => symmetricFill (g x) i j) = fun j => d*(cavitySplit i x).1 j := by
      funext j
      exact gaussianFromStandardUpper_offDiagonal u x hu s i j
    rw [hx,realRowQuadraticForm_scale,hd,← mul_sub,norm_mul,Complex.norm_of_nonneg hr.le,
      ← hA x,mul_lt_mul_iff_right₀ hr]
  have hSplit : MeasurePreserving (cavitySplit i) P (R.prod Q) :=
    measurePreserving_cavitySplit i (gaussianReal 0 1)
  change (gaussianFrom u s).real S ≤ _
  rw [← map_gaussianFromStandardUpper, map_measureReal_apply (measurable_gaussianFromStandardUpper _ _) hS,
    hEvent, ← map_measureReal_apply hSplit.measurable hT, hSplit.map_eq]
  have hTail := measureReal_prod_le_of_good_sections R Q hT (G := univ) MeasurableSet.univ
    (show (0 : ℝ) ≤ 2*Real.exp (-L^2) by positivity) (fun m _ =>
      measureReal_gaussianRow_quadraticTrace_log_deviation_le (A m) hL)
  simpa only [compl_univ,measureReal_empty,add_zero] using hTail


/-- The trace of the true minor divided by the original dimension. -/
def normalizedMinorResolventTrace {n : ℕ} (y : UpperEntries n) (i : Fin n) (E η : ℝ) : ℂ :=
  (minorResolvent y i E η).trace/(n : ℂ)

theorem minorResolvent_sum_norm_sq_eq_trace_im_div_height {n : ℕ}
    (y : UpperEntries n) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    (∑ j, ∑ k, ‖minorResolvent y i E η j k‖^2) = (minorResolvent y i E η).trace.im/η := by
  simp_rw [minorResolvent_ward y i _ E η hη]
  rw [Matrix.trace, Complex.im_sum, Finset.sum_div]
  rfl

/-- The actual Gaussian row error has Ward scale
`s sqrt(Im(m of the true minor)/(N η))`, with a logarithmic loss. -/
theorem measureReal_gaussianFrom_minorRow_ward_deviation_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) {s : ℝ} (hs : 0 < s) (E η : ℝ) (hη : 0 < η) (L : ℝ) (hL : 1 ≤ L) :
    (gaussianFrom u s).real {y |
      let A := minorResolvent y i E η
      let m := normalizedMinorResolventTrace y i E η
      let Q := realRowQuadraticForm A (fun j => symmetricFill y i j)
      200000*L^2*s*Real.sqrt (m.im/((n : ℝ)*η)) < ‖Q - (s : ℂ)*m‖} ≤ 2*Real.exp (-L^2) := by
  have h := measureReal_gaussianFrom_minorRow_quadraticTrace_le u hu i hs E η hη.ne' L hL
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  let _ : IsProbabilityMeasure (gaussianFrom u s) := by
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  refine (measureReal_mono ?_).trans h
  intro y hy
  let A := minorResolvent y i E η
  let m := normalizedMinorResolventTrace y i E η
  let Q := realRowQuadraticForm A (fun j => symmetricFill y i j)
  change 200000*L^2*s*Real.sqrt (m.im/((n : ℝ)*η)) < ‖Q-(s : ℂ)*m‖ at hy
  change s/(n : ℝ)*(200000*L^2*Real.sqrt (∑ j, ∑ k, ‖A j k‖^2)) <
    ‖Q-((s/(n : ℝ) : ℝ) : ℂ)*A.trace‖
  have hm : m.im = A.trace.im/(n : ℝ) := by
    have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    change (A.trace/(n : ℂ)).im = _
    rw [hnC,Complex.div_ofReal_im]
  have ht : ((s/(n : ℝ) : ℝ) : ℂ)*A.trace = (s : ℂ)*m := by
    unfold m normalizedMinorResolventTrace
    change _ = (s : ℂ)*(A.trace/(n : ℂ))
    push_cast
    ring
  have hf : (∑ j, ∑ k, ‖A j k‖^2) = (n : ℝ)^2*(m.im/((n : ℝ)*η)) := by
    rw [minorResolvent_sum_norm_sq_eq_trace_im_div_height y i E η hη.ne', hm]
    change A.trace.im/η = _
    field_simp [hn.ne',hη.ne']
  rw [ht,hf,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le]
  convert hy using 1
  field_simp [hn.ne']

private theorem realRowLinearForm_scale {J : Type*} [Fintype J] (a : J → ℂ)
    (d : ℝ) (x : J → ℝ) :
    realRowLinearForm a (fun j => d*x j) = (d : ℂ)*realRowLinearForm a x := by
  unfold realRowLinearForm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

private theorem measurableSet_gaussianLinearDeviation {Ω J : Type*}
    [MeasurableSpace Ω] [Fintype J] (a : Ω → J → ℂ) (x : Ω → J → ℝ)
    (ha : ∀ j, Measurable (fun w => a w j)) (hx : ∀ j, Measurable (fun w => x w j))
    (c : ℝ) :
    MeasurableSet {w | c*Real.sqrt (∑ j, ‖a w j‖^2) < ‖realRowLinearForm (a w) (x w)‖} := by
  have hSq : Measurable (fun w => ∑ j, ‖a w j‖^2) :=
    Finset.measurable_fun_sum _ fun j _ => (ha j).norm.pow_const 2
  have hF : Measurable (fun w => realRowLinearForm (a w) (x w)) := by
    unfold realRowLinearForm
    exact Finset.measurable_fun_sum _ fun j _ =>
      (ha j).mul (Complex.continuous_ofReal.measurable.comp (hx j))
  exact measurableSet_lt ((Real.continuous_sqrt.measurable.comp hSq).const_mul c) hF.norm

/-- Condition a Gaussian row on the actual complementary minor and apply the
linear tail with exact standard deviation `sqrt(s/n)`. -/
theorem measureReal_gaussianFrom_minorRow_linear_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) (j : {a : Fin n // a ≠ i}) {s : ℝ} (hs : 0 < s)
    (E η : ℝ) (hη : η ≠ 0) (L : ℝ) (hL : 0 ≤ L) :
    (gaussianFrom u s).real {y |
      let a := fun k => minorResolvent y i E η j k
      Real.sqrt (s/(n : ℝ))*(4*L*Real.sqrt (∑ k, ‖a k‖^2)) <
        ‖realRowLinearForm a (fun k => symmetricFill y i k)‖} ≤ 4*Real.exp (-L^2) := by
  let J := {a : Fin n // a ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ
  let d := Real.sqrt s*(Real.sqrt n)⁻¹
  let g := gaussianFromStandardUpper u s
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let R := Measure.pi fun _ : J => gaussianReal 0 1
  let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => gaussianReal 0 1
  let f (m : M) := paddedCavityMinor i (fun a => u a + Real.sqrt s * ((Real.sqrt n)⁻¹ *
    ((if a.val.val.1 = a.val.val.2 then Real.sqrt 2 else 1) * m a)))
  let a (m : M) (k : J) := minorResolvent (f m) i E η j k
  let b (y : UpperEntries n) (k : J) := minorResolvent y i E η j k
  let F (v : J → ℂ) := 4*L*Real.sqrt (∑ k, ‖v k‖^2)
  let S : Set (UpperEntries n) := {y | d*F (b y) <
    ‖realRowLinearForm (b y) (fun k => symmetricFill y i k)‖}
  let T : Set ((J → ℝ) × M) := {v | F (a v.2) < ‖realRowLinearForm (a v.2) v.1‖}
  have hb (k : J) : Measurable (fun y => b y k) := measurable_minorEntry i j k E η hη
  have hf : Measurable f := (measurable_paddedCavityMinor i).comp (.of_eval fun _ => by fun_prop)
  have ha (k : J) : Measurable (fun m => a m k) := (hb k).comp hf
  have hS : MeasurableSet S := by
    have h := measurableSet_gaussianLinearDeviation b (fun y (k : J) => symmetricFill y i k)
      hb (fun k => measurable_pi_apply (rowUpperIndex i k.val)) (d*(4*L))
    simpa only [S,F,mul_assoc] using h
  have hT : MeasurableSet T := measurableSet_gaussianLinearDeviation
    (fun v : (J → ℝ) × M => a v.2) Prod.fst (fun k => (ha k).comp measurable_snd)
      (fun k => (measurable_pi_apply k).comp measurable_fst) (4*L)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd : 0 < d := by unfold d; positivity
  have hEq : Real.sqrt (s/(n : ℝ)) = d := by
    rw [Real.sqrt_div hs.le,div_eq_mul_inv]
  have hA (x : UpperEntries n) : a (cavitySplit i x).2 = b (g x) := by
    funext k
    exact congrArg (fun A : Matrix J J ℂ => A j k)
      (minorResolvent_paddedCavityMinor_cavitySplit i (g x) E η)
  have hEvent : g ⁻¹' S = cavitySplit i ⁻¹' T := by
    ext x
    change d*F (b (g x)) < ‖realRowLinearForm (b (g x)) (fun k => symmetricFill (g x) i k)‖ ↔
      F (a (cavitySplit i x).2) < ‖realRowLinearForm (a (cavitySplit i x).2) (cavitySplit i x).1‖
    have hx : (fun k : J => symmetricFill (g x) i k) = fun k => d*(cavitySplit i x).1 k := by
      funext k
      exact gaussianFromStandardUpper_offDiagonal u x hu s i k
    rw [hx,realRowLinearForm_scale,norm_mul,Complex.norm_of_nonneg hd.le,
      ← hA x,mul_lt_mul_iff_right₀ hd]
  have hSplit : MeasurePreserving (cavitySplit i) P (R.prod Q) :=
    measurePreserving_cavitySplit i (gaussianReal 0 1)
  rw [hEq]
  change (gaussianFrom u s).real S ≤ _
  rw [← map_gaussianFromStandardUpper, map_measureReal_apply (measurable_gaussianFromStandardUpper _ _) hS,
    hEvent, ← map_measureReal_apply hSplit.measurable hT, hSplit.map_eq]
  have hTail := measureReal_prod_le_of_good_sections R Q hT (G := univ) MeasurableSet.univ
    (show (0 : ℝ) ≤ 4*Real.exp (-L^2) by positivity) (fun m _ =>
      measureReal_gaussianRow_linear_deviation_le (a m) hL)
  simpa only [compl_univ,measureReal_empty,add_zero] using hTail

/-- The actual off-diagonal linear form has Ward scale using the true minor's
diagonal imaginary part. -/
theorem measureReal_gaussianFrom_minorRow_linear_ward_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) (j : {a : Fin n // a ≠ i}) {s : ℝ} (hs : 0 < s)
    (E η : ℝ) (hη : 0 < η) (L : ℝ) (hL : 0 ≤ L) :
    (gaussianFrom u s).real {y |
      (4*L)*Real.sqrt (s/(n : ℝ)*(minorResolvent y i E η j j).im/η) <
        ‖realRowLinearForm (fun k => minorResolvent y i E η j k) (fun k => symmetricFill y i k)‖}
      ≤ 4*Real.exp (-L^2) := by
  have h := measureReal_gaussianFrom_minorRow_linear_le u hu i j hs E η hη.ne' L hL
  have hEq (y : UpperEntries n) :
      Real.sqrt (s/(n : ℝ))*(4*L*Real.sqrt (∑ k, ‖minorResolvent y i E η j k‖^2)) =
        (4*L)*Real.sqrt (s/(n : ℝ)*(minorResolvent y i E η j j).im/η) := by
    rw [minorResolvent_ward y i j E η hη.ne',mul_comm (Real.sqrt (s/(n : ℝ))),mul_assoc,
      mul_comm (Real.sqrt _) (Real.sqrt (s/(n : ℝ))),← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  simp_rw [hEq] at h
  exact h

/-- A Gaussian Schur quadratic form is exactly centered when conditioned on
the complementary minor, with arbitrary measurable minor-dependent coefficients
and any test for which the product is integrable. -/
theorem integral_mul_gaussianMinorRowCentered_eq_zero {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s)
    (A : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
    (hA : ∀ j k, Measurable (fun y => A y j k))
    (T : UpperEntries n → ℂ) (hT : Measurable T) :
    let F := fun y =>
      let A' := A (zeroSites y {i})
      T (zeroSites y {i})*(realRowQuadraticForm A' (fun j => symmetricFill y i j) -
        ((s/(n : ℝ) : ℝ) : ℂ)*A'.trace)
    Integrable F (gaussianFrom u s) → (∫ y, F y ∂(gaussianFrom u s)) = 0 := by
  intro F hInt
  let J := {j : Fin n // j ≠ i}
  let M := {a : UpperIndex n // ¬ IncidentTo i a} → ℝ
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let Rd := Measure.pi fun _ : J => gaussianReal 0 1
  let Q := Measure.pi fun _ : {a : UpperIndex n // ¬ IncidentTo i a} => gaussianReal 0 1
  let μ := gaussianFrom u s
  let d := Real.sqrt s*(Real.sqrt n)⁻¹
  let a := s/(n : ℝ)
  let g := gaussianFromStandardUpper u s
  let f (m : M) := paddedCavityMinor i (fun v => g (fun j => if h : ¬ IncidentTo i j then m ⟨j,h⟩ else 0) v)
  let H (v : (J → ℝ) × M) :=
    T (f v.2)*((a : ℂ)*(realRowQuadraticForm (A (f v.2)) v.1-(A (f v.2)).trace))
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd : d^2 = a := by
    unfold d a
    rw [mul_pow,inv_pow,Real.sq_sqrt hs,Real.sq_sqrt hN.le,div_eq_mul_inv]
  have hfEq (m : M) : f m = paddedCavityMinor i (fun v => u v + Real.sqrt s * ((Real.sqrt n)⁻¹ *
      ((if v.val.val.1 = v.val.val.2 then Real.sqrt 2 else 1) * m v))) := by
    unfold f
    congr 1
    funext v
    simp only [g,gaussianFromStandardUpper,dite_eq_left v.property]
  have hf : Measurable f := by
    rw [show f = _ by funext m; exact hfEq m]
    exact (measurable_paddedCavityMinor i).comp (.of_eval fun _ => by fun_prop)
  have hAf (j k : J) : Measurable (fun v : (J → ℝ) × M => A (f v.2) j k) :=
    (hA j k).comp (hf.comp measurable_snd)
  have hQuad : Measurable (fun v : (J → ℝ) × M => realRowQuadraticForm (A (f v.2)) v.1) :=
    measurable_realRowQuadraticForm (fun v : (J → ℝ) × M => A (f v.2)) Prod.fst hAf
      (fun j => (measurable_pi_apply j).comp measurable_fst)
  have hTrace : Measurable (fun v : (J → ℝ) × M => (A (f v.2)).trace) := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ fun j _ => hAf j j
  have hH : Measurable H := by
    unfold H
    exact (hT.comp (hf.comp measurable_snd)).mul ((hQuad.sub hTrace).const_mul (a : ℂ))
  have hM : MeasurePreserving g P μ :=
    ⟨measurable_gaussianFromStandardUpper u s,map_gaussianFromStandardUpper u s⟩
  have hSplit : MeasurePreserving (cavitySplit i) P (Rd.prod Q) :=
    measurePreserving_cavitySplit i (gaussianReal 0 1)
  have hEq (x : UpperEntries n) : F (g x) = H (cavitySplit i x) := by
    have hF : f (cavitySplit i x).2 = zeroSites (g x) {i} := by
      rw [hfEq]
      exact paddedCavityMinor_cavitySplit i (g x)
    have hX : (fun j : J => symmetricFill (g x) i j) = fun j => d*(cavitySplit i x).1 j := by
      funext j
      exact gaussianFromStandardUpper_offDiagonal u x hu s i j
    dsimp only [F,H]
    rw [hF,hX,realRowQuadraticForm_scale,hd,mul_sub]
    unfold a
    ring
  have hPull : Integrable (H ∘ cavitySplit i) P := by
    have hi := hM.integrable_comp_of_integrable hInt
    simpa only [Function.comp_def,hEq] using hi
  have hHInt : Integrable H (Rd.prod Q) :=
    (hSplit.integrable_comp hH.aestronglyMeasurable).mp hPull
  have hG : (∫ y, F y ∂μ) = ∫ x, F (g x) ∂P := by
    have hm : AEStronglyMeasurable F (Measure.map g P) := hM.map_eq.symm ▸ hInt.aestronglyMeasurable
    rw [← hM.map_eq,integral_map hM.measurable.aemeasurable hm]
  have hJ : (∫ x, H (cavitySplit i x) ∂P) = ∫ v, H v ∂(Rd.prod Q) := by
    rw [← hSplit.map_eq,integral_map hSplit.measurable.aemeasurable hH.aestronglyMeasurable]
  rw [hG]
  simp_rw [hEq]
  rw [hJ,integral_prod_symm H hHInt]
  have hMean (m : M) : (∫ x, H (x,m) ∂Rd) = 0 := by
    have h := integrable_integral_gaussianRow_eq_trace (A (f m))
    change (∫ x, T (f m)*((a : ℂ)*(realRowQuadraticForm (A (f m)) x-(A (f m)).trace)) ∂Rd) = 0
    rw [integral_const_mul,integral_const_mul,integral_sub h.1 (integrable_const _),h.2,integral_const]
    simp
  simp_rw [hMean]
  simp


end LevyProbe
