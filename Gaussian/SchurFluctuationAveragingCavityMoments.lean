module

public import Gaussian.SchurFluctuationAveragingHighMoments
public import Gaussian.DeformedRowConcentration
import Mathlib.MeasureTheory.Integral.Prod

/-! Transport a frozen Gaussian moment through the actual matrix row decomposition. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LevyProbe

private theorem measurable_norm_pow_centeredRow {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (A : Ω → Matrix J J ℂ) (r : Ω → J → ℝ) (a : ℝ) (k : ℕ)
    (hA : ∀ i j, Measurable (fun x => A x i j)) (hr : ∀ i, Measurable (fun x => r x i)) :
    Measurable (fun x => ‖realRowQuadraticForm (A x) (r x) - (a : ℂ)*(A x).trace‖^k) := by
  have hR (i : J) : Measurable (fun x => (r x i : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hr i)
  have hT : Measurable (fun x => (A x).trace) := by
    unfold Matrix.trace
    exact Finset.measurable_fun_sum _ fun i _ => hA i i
  have hQ : Measurable (fun x => realRowQuadraticForm (A x) (r x)) := by
    unfold realRowQuadraticForm dotProduct Matrix.mulVec
    exact Finset.measurable_fun_sum _ fun i _ => (hR i).mul
      (Finset.measurable_fun_sum _ fun j _ => (hA i j).mul (hR j))
  exact (hQ.sub (hT.const_mul _)).norm.pow_const _

private theorem cavityMoment_realRowQuadraticForm_scale {J : Type*} [Fintype J]
    (A : Matrix J J ℂ) (d : ℝ) (r : J → ℝ) :
    realRowQuadraticForm A (fun j => d*r j) =
      ((d^2 : ℝ) : ℂ)*realRowQuadraticForm A r := by
  simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Complex.ofReal_pow,Complex.ofReal_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- A positive integer moment of a Gaussian row with an arbitrary measurable
coefficient on the complementary minor is bounded by the same moment of its
Frobenius norm. Only this coefficient moment needs to be integrable. -/
theorem integrable_norm_pow_gaussianMinorRowCentered_and_integral_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s)
    (D : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
    (hD : ∀ j l, Measurable (fun y => D y j l)) {k : ℕ} (hk : 0 < k) :
    let μ := gaussianFrom u s
    let a := s / (n : ℝ)
    let C (y : UpperEntries n) := D (zeroSites y {i})
    let F (y : UpperEntries n) :=
      ‖realRowQuadraticForm (C y) (fun j => symmetricFill y i j) - (a : ℂ) * (C y).trace‖^k
    let K (y : UpperEntries n) := (Real.sqrt (∑ j, ∑ l, ‖C y j l‖^2))^k
    Integrable K μ →
      Integrable F μ ∧
        (∫ y, F y ∂μ) ≤ 2 * Real.exp 1 * (k.factorial : ℝ) * (200000 * a)^k *
          (∫ y, K y ∂μ) := by
  intro μ a C F K hK
  let J := {j : Fin n // j ≠ i}
  let M := {q : UpperIndex n // ¬ IncidentTo i q} → ℝ
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let R := Measure.pi fun _ : J => gaussianReal 0 1
  let Q := Measure.pi fun _ : {q : UpperIndex n // ¬ IncidentTo i q} => gaussianReal 0 1
  let g := gaussianFromStandardUpper u s
  let d := Real.sqrt s * (Real.sqrt n)⁻¹
  let f (m : M) := paddedCavityMinor i (fun q => u q + Real.sqrt s * ((Real.sqrt n)⁻¹ *
      ((if q.val.val.1 = q.val.val.2 then Real.sqrt 2 else 1) * m q)))
  let H (v : (J → ℝ) × M) := a^k *
    ‖realRowQuadraticForm (D (f v.2)) v.1 - (D (f v.2)).trace‖^k
  let B (m : M) := (Real.sqrt (∑ j, ∑ l, ‖D (f m) j l‖^2))^k
  let c := 2 * Real.exp 1 * (k.factorial : ℝ) * (200000 * a)^k
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ha : 0 ≤ a := div_nonneg hs hn.le
  have hd : d^2 = a := by
    unfold d a
    rw [mul_pow,inv_pow,Real.sq_sqrt hs,Real.sq_sqrt hn.le,div_eq_mul_inv]
  have hf : Measurable f := (measurable_paddedCavityMinor i).comp (.of_eval fun _ => by fun_prop)
  have hF : Measurable F := measurable_norm_pow_centeredRow C _ a k
    (fun j l => (hD j l).comp (measurable_zeroSites {i}))
    (fun j => measurable_pi_apply (rowUpperIndex i j.val))
  have hH : Measurable H := by
    apply Measurable.const_mul (c := a^k)
    simpa only [Complex.ofReal_one,one_mul] using (measurable_norm_pow_centeredRow
      (fun v : (J → ℝ) × M => D (f v.2)) Prod.fst 1 k
      (fun j l => (hD j l).comp (hf.comp measurable_snd))
      (fun j => (measurable_pi_apply j).comp measurable_fst))
  have hB : Measurable B := (Real.continuous_sqrt.measurable.comp
    (Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun l _ =>
      ((hD j l).comp hf).norm.pow_const 2)).pow_const k
  have hM : MeasurePreserving g P μ :=
    ⟨measurable_gaussianFromStandardUpper u s,map_gaussianFromStandardUpper u s⟩
  have hSplit : MeasurePreserving (cavitySplit i) P (R.prod Q) :=
    measurePreserving_cavitySplit i (gaussianReal 0 1)
  have hSnd : MeasurePreserving (Prod.snd ∘ cavitySplit i) P Q :=
    (measurePreserving_snd (μ := R) (ν := Q)).comp hSplit
  have hfSplit (x : UpperEntries n) : f (cavitySplit i x).2 = zeroSites (g x) {i} :=
    paddedCavityMinor_cavitySplit i (g x)
  have hRow (x : UpperEntries n) (j : J) : symmetricFill (g x) i j = d * (cavitySplit i x).1 j := by
    let b := rowUpperIndex i j.val
    have hb : b.val.1 ≠ b.val.2 := by
      rcases le_total i j.val with h | h
      · simpa only [b,rowUpperIndex,min_eq_left h,max_eq_right h] using Ne.symm j.property
      · simpa only [b,rowUpperIndex,min_eq_right h,max_eq_left h] using j.property
    have hbu : u b = 0 := hu i j.val (Ne.symm j.property)
    change gaussianFromStandardUpper u s x b = _ * x b
    unfold gaussianFromStandardUpper d
    rw [hbu,ite_eq_right hb,one_mul,zero_add,mul_assoc]
  have hEq (x : UpperEntries n) : F (g x) = H (cavitySplit i x) := by
    dsimp only [F,C,H]
    rw [hfSplit,show (fun j : J => symmetricFill (g x) i j) =
      fun j => d * (cavitySplit i x).1 j from funext (hRow x),
      cavityMoment_realRowQuadraticForm_scale,hd,← mul_sub,norm_mul,Complex.norm_of_nonneg ha,mul_pow]
  have hMinorEq (x : UpperEntries n) : K (g x) = B (cavitySplit i x).2 := by
    dsimp only [K,C,B]
    rw [hfSplit]
  have hKQ : Integrable B Q := by
    refine (hSnd.integrable_comp hB.aestronglyMeasurable).mp ?_
    simpa only [Function.comp_def,← hMinorEq] using hM.integrable_comp_of_integrable hK
  have hFrozen (m : M) : Integrable (fun x => H (x,m)) R ∧
      (∫ x, H (x,m) ∂R) ≤ c * B m := by
    obtain ⟨hI,hJ⟩ := integrable_gaussianRow_quadraticTrace_pow_and_integral_le (D (f m)) hk
    refine ⟨hI.const_mul _,?_⟩
    change (∫ x, a^k * ‖realRowQuadraticForm (D (f m)) x - (D (f m)).trace‖^k ∂R) ≤ _
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hJ (pow_nonneg ha _)).trans_eq ?_
    simp only [c,B,mul_pow]
    ring
  have hHNonneg (v : (J → ℝ) × M) : 0 ≤ H v :=
    mul_nonneg (pow_nonneg ha _) (pow_nonneg (norm_nonneg _) _)
  have hHInt : Integrable H (R.prod Q) := by
    apply (integrable_prod_iff' hH.aestronglyMeasurable).mpr
    refine ⟨ae_of_all Q (fun m => (hFrozen m).1), (hKQ.const_mul c).mono' ?_ ?_⟩
    · exact hH.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · refine ae_of_all Q fun m => ?_
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simpa only [Real.norm_of_nonneg (hHNonneg _)] using (hFrozen m).2
  have hFI : Integrable F μ := by
    refine (hM.integrable_comp hF.aestronglyMeasurable).mp ?_
    simpa only [Function.comp_def,hEq] using hSplit.integrable_comp_of_integrable hHInt
  have hTransport (U : UpperEntries n → ℝ) (hU : AEStronglyMeasurable U μ) :
      (∫ y, U y ∂μ) = ∫ x, U (g x) ∂P := by
    rw [← hM.map_eq] at hU ⊢
    exact integral_map hM.measurable.aemeasurable hU
  have hKIntegral : (∫ m, B m ∂Q) = ∫ y, K y ∂μ := by
    rw [hTransport K hK.aestronglyMeasurable]
    simp_rw [hMinorEq]
    rw [← hSnd.map_eq,integral_map hSnd.measurable.aemeasurable hB.aestronglyMeasurable]
    rfl
  have hProduct : (∫ x, H (cavitySplit i x) ∂P) = ∫ v, H v ∂(R.prod Q) := by
    rw [← hSplit.map_eq,integral_map hSplit.measurable.aemeasurable hH.aestronglyMeasurable]
  refine ⟨hFI,?_⟩
  change (∫ y, F y ∂μ) ≤ c * (∫ y, K y ∂μ)
  rw [hTransport F hFI.aestronglyMeasurable]
  simp_rw [hEq]
  rw [hProduct,integral_prod_symm H hHInt]
  calc
    _ ≤ ∫ m, c * B m ∂Q := integral_mono hHInt.integral_prod_right
      (hKQ.const_mul c) fun m => (hFrozen m).2
    _ = _ := by rw [integral_const_mul,hKIntegral]

end LevyProbe
