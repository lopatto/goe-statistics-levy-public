module

public import Gaussian.SchurFluctuationMoments
import Gaussian.GOEConditioning
import Comparison.ResolventHeight
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Arbitrary finite products in Gaussian Schur fluctuation averaging. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace LevyProbe

private theorem pointwise_star_eq {Ω : Type*} (f : Ω → ℂ) :
    (fun y => star (f y)) = star f :=
  funext fun y => (Pi.star_apply f y).symm

private theorem measurable_star_complex {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ}
    (hf : Measurable f) : Measurable (fun y => star (f y)) := by
  rw [show (fun y => star (f y)) = (starRingEnd ℂ) ∘ f from
    funext fun y => (starRingEnd_apply (f y)).symm]
  exact Complex.continuous_conj.measurable.comp hf

/-- Every finite moment of a masked Gaussian Schur error exists at positive height. -/
theorem memLp_gaussianSchurFluctuation_of_ne_top {n : ℕ} (u : UpperEntries n) (s : ℝ)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun y : UpperEntries n => gaussianSchurFluctuation y s i S E η) p
      (gaussianFrom u s) := by
  by_cases hp₀ : p = 0
  · rw [hp₀,memLp_zero_iff_aestronglyMeasurable]
    exact (measurable_gaussianSchurFluctuation s i S E η hη.ne').aestronglyMeasurable
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let q : ℝ≥0∞ := 2*p
  have hq : q ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  let _ : ENNReal.HolderTriple q q p := .of_toReal (by
    rw [show q.toReal = 2*p.toReal by simp [q,ENNReal.toReal_mul]]
    refine ⟨?_,by positivity,by positivity⟩
    field_simp [hpr.ne']
    norm_num)
  let J := {j : Fin n // j ≠ i}
  let A (y : UpperEntries n) := excludedSchurCoefficient y i S E η
  let r (j : J) (y : UpperEntries n) : ℂ := symmetricFill y i j
  have hR (j : J) : MemLp (r j) q μ :=
    (memLp_gaussianFrom_coordinate u s (rowUpperIndex i j.val) hq).ofReal
  have hMeas (j k : J) : Measurable (fun y => A y j k) :=
    measurable_excludedSchurCoefficient i S j k E η hη.ne'
  have hCap (y : UpperEntries n) (j k : J) : ‖A y j k‖ ≤ η⁻¹ := by
    unfold A excludedSchurCoefficient
    rw [Matrix.of_apply]
    by_cases h : j.val ∈ S ∨ k.val ∈ S
    · rw [ite_eq_left h,norm_zero]
      positivity
    · rw [ite_eq_right h]
      exact norm_resolventEntry_le_inv_height _ _ _ E hη
  have hTerm (j k : J) : MemLp (fun y => r j y*(A y j k*r k y)) p μ := by
    have hPair := MemLp.fun_mul (hR j) (hR k) (r := p)
    refine hPair.of_le_mul (c := η⁻¹)
      ((hR j).aestronglyMeasurable.mul ((hMeas j k).aestronglyMeasurable.mul
        (hR k).aestronglyMeasurable)) (Filter.Eventually.of_forall ?_)
    intro y
    simp only [norm_mul]
    calc
      _ = ‖A y j k‖*(‖r j y‖*‖r k y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCap y j k) (by positivity)
  have hQuad : MemLp (fun y => realRowQuadraticForm (A y) (fun j => symmetricFill y i j)) p μ := by
    simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Finset.mul_sum]
    exact memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => hTerm j k
  have hTrace : MemLp (fun y => (A y).trace) p μ := by
    unfold Matrix.trace
    simp_rw [Matrix.diag_apply]
    refine memLp_finsetSum _ fun j _ => ?_
    refine (memLp_const (η⁻¹ : ℝ)).of_le (hMeas j j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hη.le)] using hCap y j j
  exact hQuad.sub (hTrace.const_mul _)

/-- A finite product of original or conjugate Gaussian Schur errors is integrable,
including with arbitrary additional finite deletions at each factor. -/
theorem integrable_prod_gaussianSchurFluctuation {n : ℕ} (u : UpperEntries n) (s : ℝ)
    (E η : ℝ) (hη : 0 < η) {ι : Type*} (T : Finset ι)
    (j : ι → Fin n) (S : ι → Finset (Fin n)) (conjugate : ι → Bool) :
    Integrable (fun y : UpperEntries n => ∏ a ∈ T,
      if conjugate a then star (gaussianSchurFluctuation y s (j a) (S a) E η)
      else gaussianSchurFluctuation y s (j a) (S a) E η) (gaussianFrom u s) := by
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  by_cases hT : T = ∅
  · subst T
    simpa only [Finset.prod_empty] using (integrable_const (1 : ℂ) (μ := μ))
  let p : ℝ≥0∞ := (T.card : ℕ)
  have hp₀ : p ≠ 0 := by
    have h := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
    simpa [p] using h.ne'
  have hpTop : p ≠ ∞ := ENNReal.natCast_ne_top _
  let f (a : ι) (y : UpperEntries n) : ℂ := if conjugate a
    then star (gaussianSchurFluctuation y s (j a) (S a) E η)
    else gaussianSchurFluctuation y s (j a) (S a) E η
  have hF (a : ι) : MemLp (f a) p μ := by
    have h := memLp_gaussianSchurFluctuation_of_ne_top u s (j a) (S a) E η hη hpTop
    by_cases ha : conjugate a
    · simpa only [f,ite_eq_left ha,pointwise_star_eq] using h.star
    · simpa only [f,ite_eq_right ha] using h
  have hProd := MemLp.fun_prod (f := f) (s := T) (p := fun _ => p) fun a _ => hF a
  have hExp : (∑ _a ∈ T, p⁻¹)⁻¹ = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,show (T.card : ℝ≥0∞) = p from rfl,
      ENNReal.mul_inv_cancel hp₀ hpTop,inv_one]
  rw [hExp] at hProd
  exact memLp_one_iff_integrable.mp hProd

/-- In a product of centered masked Gaussian Schur errors, a singleton index
whose site is deleted in every other factor forces the expectation to vanish.
Complex conjugation is permitted independently at each factor. -/
theorem integral_prod_gaussianSchurFluctuation_eq_zero_of_singleton {n : ℕ}
    (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η)
    {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (j : ι → Fin n) (S : ι → Finset (Fin n)) (conjugate : ι → Bool)
    (a : ι) (ha : a ∈ T)
    (hSingle : ∀ b ∈ T, b ≠ a → j b ≠ j a)
    (hDeletes : ∀ b ∈ T, b ≠ a → j a ∈ S b) :
    (∫ y : UpperEntries n, (∏ b ∈ T,
      if conjugate b then star (gaussianSchurFluctuation y s (j b) (S b) E η)
      else gaussianSchurFluctuation y s (j b) (S b) E η) ∂(gaussianFrom u s)) = 0 := by
  let μ := gaussianFrom u s
  let Z (b : ι) (y : UpperEntries n) := gaussianSchurFluctuation y s (j b) (S b) E η
  let F (b : ι) (y : UpperEntries n) := if conjugate b then star (Z b y) else Z b y
  let P (y : UpperEntries n) := ∏ b ∈ T, F b y
  let test (y : UpperEntries n) := ∏ b ∈ T.erase a, F b y
  have hInt : Integrable P μ := integrable_prod_gaussianSchurFluctuation u s E η hη T j S conjugate
  have hMeas : Measurable test := Finset.measurable_fun_prod _ fun b _ => by
    have hb := measurable_gaussianSchurFluctuation s (j b) (S b) E η hη.ne'
    by_cases h : conjugate b
    · simpa only [F,ite_eq_left h] using measurable_star_complex hb
    · simpa only [F,ite_eq_right h] using hb
  have hTest (y : UpperEntries n) : test (zeroSites y {j a}) = test y := by
    unfold test
    refine Finset.prod_congr rfl fun b hb => ?_
    obtain ⟨hne,hbT⟩ := Finset.mem_erase.mp hb
    have h := gaussianSchurFluctuation_zeroSites y s (j b) (S b) {j a}
      (by simpa only [Finset.mem_singleton] using hSingle b hbT hne)
      (Finset.singleton_subset_iff.2 (hDeletes b hbT hne)) E η
    change Z b (zeroSites y {j a}) = Z b y at h
    simp only [F,h]
  have hP (y : UpperEntries n) : P y = test y * F a y :=
    (Finset.prod_erase_mul T (fun b => F b y) ha).symm
  change (∫ y, P y ∂μ) = 0
  by_cases hConj : conjugate a
  · have hRe (y : UpperEntries n) :
        star (test (zeroSites y {j a})) * Z a y = star (P y) := by
      rw [hTest,hP,star_mul]
      simp only [F,ite_eq_left hConj,star_star,mul_comm]
    have hIntegrable : Integrable (fun y => star (test (zeroSites y {j a}))*Z a y) μ := by
      simpa only [hRe,pointwise_star_eq] using
        memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hInt).star)
    have hCenter := integral_mul_gaussianSchurFluctuation_eq_zero u hu hs (j a) (S a)
      E η hη.ne' (fun y => star (test y)) (measurable_star_complex hMeas)
      hIntegrable
    change (∫ y, star (test (zeroSites y {j a}))*Z a y ∂μ) = 0 at hCenter
    simp only [hRe] at hCenter
    rw [show (∫ y, star (P y) ∂μ) = star (∫ y, P y ∂μ) from by
      simpa only [starRingEnd_apply] using (integral_conj (μ := μ) (f := P))] at hCenter
    simpa only [star_star,star_zero] using congrArg star hCenter
  · have hRe (y : UpperEntries n) :
        test (zeroSites y {j a}) * Z a y = P y := by
      rw [hTest,hP]
      simp only [F,ite_eq_right hConj]
    have hIntegrable : Integrable (fun y => test (zeroSites y {j a})*Z a y) μ := by
      simpa only [hRe] using hInt
    have hCenter := integral_mul_gaussianSchurFluctuation_eq_zero u hu hs (j a) (S a)
      E η hη.ne' test hMeas hIntegrable
    change (∫ y, test (zeroSites y {j a})*Z a y ∂μ) = 0 at hCenter
    simpa only [hRe] using hCenter

end LevyProbe
