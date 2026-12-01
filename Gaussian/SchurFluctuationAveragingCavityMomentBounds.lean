module

public import Gaussian.SchurFluctuationAveragingCavityMoments
public import Gaussian.SchurWickConditioning
import Gaussian.GOEConditioning
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Matrix.Normed

/-! Good-event coefficient bounds and arbitrary masked linear combinations
for Gaussian row moments. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators Matrix.Norms.Frobenius

namespace LevyProbe

/-- A Frobenius bound on a good event and a global bound on its complement
control the actual positive integer moment of a Gaussian row. The event may
depend on the whole matrix. -/
theorem integral_norm_pow_gaussianMinorRowCentered_le_of_good {n : ℕ}
    (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s)
    (D : UpperEntries n → Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ)
    (hD : ∀ j l, Measurable (fun y => D y j l)) {k : ℕ} (hk : 0 < k)
    (G : Set (UpperEntries n)) (hG : MeasurableSet G)
    {b B : ℝ} (hb : 0 ≤ b)
    (hGood : ∀ y ∈ G, ‖D (zeroSites y {i})‖ ≤ b)
    (hGlobal : ∀ y, ‖D (zeroSites y {i})‖ ≤ B) :
    let μ := gaussianFrom u s
    let a := s / (n : ℝ)
    let C (y : UpperEntries n) := D (zeroSites y {i})
    (∫ y, ‖realRowQuadraticForm (C y) (fun j => symmetricFill y i j) -
        (a : ℂ) * (C y).trace‖^k ∂μ) ≤
      2 * Real.exp 1 * (k.factorial : ℝ) * (200000 * a)^k *
        (b^k + B^k * μ.real Gᶜ) := by
  intro μ a C
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let K (y : UpperEntries n) := ‖C y‖^k
  have hMeas : Measurable K := by
    change Measurable (fun y => ‖C y‖^k)
    simp_rw [frobenius_norm_def,← Real.sqrt_eq_rpow]
    exact (Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun j _ =>
      Finset.measurable_fun_sum _ fun l _ =>
        ((hD j l).comp (measurable_zeroSites {i})).norm.pow_const 2)).pow_const k
  have hK₀ (y : UpperEntries n) : 0 ≤ K y := pow_nonneg (norm_nonneg _) _
  have hKCap (y : UpperEntries n) : K y ≤ B^k :=
    pow_le_pow_left₀ (norm_nonneg _) (hGlobal y) _
  have hInt : Integrable K μ := (integrable_const (B^k)).mono' hMeas.aestronglyMeasurable
    (ae_of_all μ fun y => by rw [Real.norm_of_nonneg (hK₀ y)]; exact hKCap y)
  have hKEq : (fun y => (Real.sqrt (∑ j, ∑ l, ‖C y j l‖^2))^k) = K := by
    funext y
    change (Real.sqrt (∑ j, ∑ l, ‖C y j l‖^2))^k = ‖C y‖^k
    rw [frobenius_norm_def,Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
  have hFrob : Integrable (fun y => (Real.sqrt (∑ j, ∑ l, ‖C y j l‖^2))^k) μ :=
    hKEq.symm ▸ hInt
  have hBound := (integrable_norm_pow_gaussianMinorRowCentered_and_integral_le
    u hu i hs D hD hk hFrob).2
  change (∫ y, ‖realRowQuadraticForm (C y) (fun j : {j : Fin n // j ≠ i} =>
    symmetricFill y i j) - (a : ℂ) * (C y).trace‖^k ∂μ) ≤
    2 * Real.exp 1 * (k.factorial : ℝ) * (200000 * a)^k *
      (∫ y, (Real.sqrt (∑ j, ∑ l, ‖C y j l‖^2))^k ∂μ) at hBound
  rw [hKEq] at hBound
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (∫ y, K y ∂μ) ≤ _
  let J := Gᶜ.indicator (fun _ : UpperEntries n => B^k)
  have hJI : Integrable J μ := (integrable_const (B^k)).indicator hG.compl
  have hDom (y : UpperEntries n) : K y ≤ b^k + J y := by
    by_cases hy : y ∈ G
    · have hy' : y ∉ Gᶜ := fun h => h hy
      rw [show J y = 0 from indicator_of_notMem hy' _ ,add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGood y hy) _
    · have hy' : y ∈ Gᶜ := hy
      rw [show J y = B^k from indicator_of_mem hy' _]
      exact (hKCap y).trans (le_add_of_nonneg_left (pow_nonneg hb _))
  calc
    _ ≤ ∫ y, b^k + J y ∂μ := integral_mono hInt ((integrable_const (b^k)).add hJI) hDom
    _ = _ := by
      rw [integral_add (integrable_const _) hJI,integral_const,probReal_univ,one_smul]
      unfold J
      rw [integral_indicator_const _ hG.compl,smul_eq_mul,mul_comm (μ.real Gᶜ)]

/-- The centered row quadratic form is linear in the coefficient matrix. -/
def centeredRowCoefficientMap {J : Type*} [Fintype J] (a : ℝ) (r : J → ℝ) :
    Matrix J J ℂ →ₗ[ℂ] ℂ where
  toFun A := realRowQuadraticForm A r - (a : ℂ) * A.trace
  map_add' A B := by
    simp only [realRowQuadraticForm,Matrix.add_mulVec,dotProduct_add,Matrix.trace_add]
    ring
  map_smul' c A := by
    simp only [realRowQuadraticForm,Matrix.smul_mulVec,dotProduct_smul,Matrix.trace_smul,
      RingHom.id_apply,smul_eq_mul]
    ring

/-- The good-event row moment bound applies to every finite linear combination
of masked Schur fluctuations, including mixed differences indexed by subsets. -/
theorem integral_norm_pow_gaussianSchurFluctuation_sum_le_of_good {n : ℕ}
    (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    (i : Fin n) {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η)
    {k : ℕ} (hk : 0 < k)
    {I : Type*} (T : Finset I) (S : I → Finset (Fin n)) (c : I → ℂ)
    (G : Set (UpperEntries n)) (hG : MeasurableSet G)
    {b B : ℝ} (hb : 0 ≤ b) :
    let μ := gaussianFrom u s
    let a := s / (n : ℝ)
    let D (y : UpperEntries n) := ∑ t ∈ T, c t • excludedSchurCoefficient y i (S t) E η
    (∀ y ∈ G, ‖D y‖ ≤ b) → (∀ y, ‖D y‖ ≤ B) →
      (∫ y, ‖∑ t ∈ T, c t * gaussianSchurFluctuation y s i (S t) E η‖^k ∂μ) ≤
        2 * Real.exp 1 * (k.factorial : ℝ) * (200000 * a)^k *
          (b^k + B^k * μ.real Gᶜ) := by
  intro μ a D hGood hGlobal
  have hD (j l : {j : Fin n // j ≠ i}) : Measurable (fun y => D y j l) := by
    simp only [D,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun t _ =>
      (measurable_excludedSchurCoefficient i (S t) j l E η hη.ne').const_mul (c t)
  have hZero (y : UpperEntries n) : D (zeroSites y {i}) = D y := by
    simp only [D,excludedSchurCoefficient_zeroRow]
  have h := integral_norm_pow_gaussianMinorRowCentered_le_of_good u hu i hs D hD hk G hG
    hb (fun y hy => hZero y ▸ hGood y hy) (fun y => hZero y ▸ hGlobal y)
  have hLin (y : UpperEntries n) :
      (∑ t ∈ T, c t * gaussianSchurFluctuation y s i (S t) E η) =
        realRowQuadraticForm (D (zeroSites y {i})) (fun j => symmetricFill y i j) -
          (a : ℂ) * (D (zeroSites y {i})).trace := by
    let L := centeredRowCoefficientMap a (fun j : {j : Fin n // j ≠ i} => symmetricFill y i j)
    rw [hZero]
    change (∑ t ∈ T, c t * L (excludedSchurCoefficient y i (S t) E η)) = L (D y)
    rw [show D y = ∑ t ∈ T, c t • excludedSchurCoefficient y i (S t) E η from rfl,map_sum]
    simp only [map_smul,smul_eq_mul]
  change (∫ y, ‖∑ t ∈ T, c t * gaussianSchurFluctuation y s i (S t) E η‖^k ∂μ) ≤ _
  simp_rw [hLin]
  exact h

end LevyProbe
