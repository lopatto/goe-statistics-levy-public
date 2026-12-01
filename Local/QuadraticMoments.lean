module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.Norm

/-! Second moments of an off-diagonal quadratic form in independent centered entries. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def pairMultiplicity (i j a : ι) : ℕ :=
  (if a = i then 1 else 0) + (if a = j then 1 else 0)

omit [Fintype ι] in
private theorem pairMultiplicity_le_one {i j : ι} (hij : i ≠ j) (a : ι) :
    pairMultiplicity i j a ≤ 1 := by
  by_cases hi : a = i
  · subst a
    simp [pairMultiplicity, hij]
  · by_cases hj : a = j <;> simp [pairMultiplicity, hi, hj, hij.symm]

private theorem prod_pairMultiplicity (x : ι → ℝ) (i j : ι) :
    (∏ a, x a ^ pairMultiplicity i j a) = x i * x j := by
  simp only [pairMultiplicity, pow_add, Finset.prod_mul_distrib]
  have hpow (a b : ι) :
      x a ^ (if a = b then (1 : ℕ) else 0) = if a = b then x a else 1 := by
    split <;> simp
  simp only [hpow, Fintype.prod_ite_eq']

private theorem prod_two_pairMultiplicities (x : ι → ℝ) (i j k l : ι) :
    (∏ a, x a ^ (pairMultiplicity i j a + pairMultiplicity k l a)) =
      x i * x j * (x k * x l) := by
  simp only [pow_add, Finset.prod_mul_distrib, prod_pairMultiplicity]

variable (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] [DecidableEq ι] in
private theorem integrable_pow_of_le_two
    (h₁ : ∀ i, Integrable (fun x : ℝ => x) (μ i))
    (h₂ : ∀ i, Integrable (fun x : ℝ => x^2) (μ i)) {m : ℕ} (hm : m ≤ 2) (i : ι) :
    Integrable (fun x : ℝ => x^m) (μ i) := by
  interval_cases m
  · simpa only [pow_zero] using (integrable_const (μ := μ i) (1 : ℝ))
  · simpa only [pow_one] using h₁ i
  · exact h₂ i

/-- `tiestimateprobability2`: each term of the second-moment expansion is integrable
using only the one-coordinate first and second moments. -/
theorem integrable_product_four_of_distinct_pairs
    (h₁ : ∀ i, Integrable (fun x : ℝ => x) (μ i))
    (h₂ : ∀ i, Integrable (fun x : ℝ => x^2) (μ i))
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    Integrable (fun x : ι → ℝ => x i * x j * (x k * x l)) (Measure.pi μ) := by
  simp_rw [← prod_two_pairMultiplicities]
  exact Integrable.fintype_prod (fun a => integrable_pow_of_le_two μ h₁ h₂
    (Nat.add_le_add (pairMultiplicity_le_one hij a) (pairMultiplicity_le_one hkl a)) a)

omit [Fintype ι] in
private theorem integral_pairMultiplicity_double {i j : ι} (hij : i ≠ j) (a : ι) :
    (∫ x : ℝ, x ^ (pairMultiplicity i j a + pairMultiplicity i j a) ∂(μ a)) =
      ((if a = i then (∫ x : ℝ, x^2 ∂(μ a)) else 1) *
       (if a = j then (∫ x : ℝ, x^2 ∂(μ a)) else 1)) := by
  by_cases hi : a = i
  · subst a
    simp [pairMultiplicity, hij]
  · by_cases hj : a = j
    · subst a
      simp [pairMultiplicity, hij.symm]
    · simp [pairMultiplicity, hi, hj]

omit [Fintype ι] in
private theorem absent_in_second_pair {i j k l : ι} (hij : i ≠ j)
    (h : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
  by_cases hik : i = k
  · refine Or.inr ⟨fun hjk => hij (hik.trans hjk.symm), fun hjl => h (Or.inl ⟨hik, hjl⟩)⟩
  · by_cases hil : i = l
    · exact Or.inr ⟨fun hjk => h (Or.inr ⟨hil, hjk⟩), fun hjl => hij (hil.trans hjl.symm)⟩
    · exact Or.inl ⟨hik, hil⟩

/-- `tiestimateprobability2`: centering leaves exactly the two possible pairings
in the off-diagonal second-moment expansion. -/
theorem integral_product_four_of_centered_distinct_pairs
    (h₀ : ∀ i, ∫ x : ℝ, x ∂(μ i) = 0)
    {i j k l : ι} (hij : i ≠ j) :
    (∫ x : ι → ℝ, x i * x j * (x k * x l) ∂(Measure.pi μ)) =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then
        (∫ x : ℝ, x^2 ∂(μ i)) * (∫ x : ℝ, x^2 ∂(μ j)) else 0 := by
  have hfubini :
      (∫ x : ι → ℝ, x i * x j * (x k * x l) ∂(Measure.pi μ)) =
        ∏ a, ∫ x : ℝ, x ^ (pairMultiplicity i j a + pairMultiplicity k l a) ∂(μ a) := by
    calc
      _ = (∫ x : ι → ℝ, ∏ a, x a ^ (pairMultiplicity i j a + pairMultiplicity k l a)
        ∂(Measure.pi μ)) := integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (prod_two_pairMultiplicities x i j k l).symm)
      _ = _ := integral_fintype_prod_eq_prod _
  rw [hfubini]
  split
  · rename_i h
    have hmult (a : ι) : pairMultiplicity k l a = pairMultiplicity i j a := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Nat.add_comm _ _
    simp only [hmult, integral_pairMultiplicity_double μ hij, Finset.prod_mul_distrib,
      Fintype.prod_ite_eq']
  · rename_i h
    rcases absent_in_second_pair hij h with ⟨hik, hil⟩ | ⟨hjk, hjl⟩
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [pairMultiplicity, hij, hik, hil] using h₀ i
    · apply Finset.prod_eq_zero (Finset.mem_univ j)
      simpa [pairMultiplicity, hij.symm, hjk, hjl] using h₀ j


/-- `tiestimateprobability2`: all ordered pairs of distinct coordinates. -/
def orderedOffDiagonalPairs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  (Finset.univ : Finset ι).offDiag

private theorem mem_orderedOffDiagonalPairs (p : ι × ι) : p ∈ orderedOffDiagonalPairs ι ↔ p.1 ≠ p.2 := by
  simp [orderedOffDiagonalPairs, Finset.mem_offDiag]

private theorem orderedOffDiagonalPairs_swap_mem {p : ι × ι} (hp : p ∈ orderedOffDiagonalPairs ι) :
    p.swap ∈ orderedOffDiagonalPairs ι :=
  (mem_orderedOffDiagonalPairs _).2 ((mem_orderedOffDiagonalPairs _).1 hp).symm

/-- `tiestimateprobability2`: ordered off-diagonal quadratic sum. -/
def offDiagonalQuadratic {K : Type*} [Ring K] [Algebra ℝ K]
    (a : ι → ι → K) (x : ι → ℝ) : K :=
  ∑ p ∈ orderedOffDiagonalPairs ι, (x p.1 * x p.2) • a p.1 p.2

/-- `sitisi`: decompose a finite quadratic sum into its diagonal and ordered off-diagonal parts. -/
theorem sum_quadratic_eq_diagonal_add_offDiagonal {K : Type*} [Ring K] [Algebra ℝ K]
    (a : ι → ι → K) (x : ι → ℝ) :
    (∑ j, ∑ k, (x j*x k) • a j k) =
      (∑ j, (x j)^2 • a j j) + offDiagonalQuadratic a x := by
  let f (p : ι × ι) := (x p.1*x p.2) • a p.1 p.2
  change (∑ j, ∑ k, f (j,k)) = _
  rw [← Fintype.sum_prod_type f]
  have hdiag : (Finset.univ : Finset (ι × ι)).filter (fun p => p.1 = p.2) =
      (Finset.univ : Finset ι).diag := by ext p; simp
  have hoff : (Finset.univ : Finset (ι × ι)).filter (fun p => ¬ p.1 = p.2) =
      orderedOffDiagonalPairs ι := by ext p; simp [orderedOffDiagonalPairs]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : ι × ι => p.1 = p.2) f,
    hdiag, hoff]
  simp [Finset.diag, Finset.sum_map, Function.diag, offDiagonalQuadratic, f, pow_two]

private theorem offDiagonalQuadratic_real_sq (a : ι → ι → ℝ) (x : ι → ℝ) :
    offDiagonalQuadratic a x ^ 2 = ∑ p ∈ orderedOffDiagonalPairs ι, ∑ q ∈ orderedOffDiagonalPairs ι,
      (a p.1 p.2 * a q.1 q.2) * (x p.1 * x p.2 * (x q.1 * x q.2)) := by
  simp only [offDiagonalQuadratic, smul_eq_mul, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private theorem integrable_offDiagonalQuadratic_real_sq (a : ι → ι → ℝ)
    (h₁ : ∀ i, Integrable (fun x : ℝ => x) (μ i))
    (h₂ : ∀ i, Integrable (fun x : ℝ => x^2) (μ i)) :
    Integrable (fun x : ι → ℝ => offDiagonalQuadratic a x ^ 2) (Measure.pi μ) := by
  simp_rw [offDiagonalQuadratic_real_sq]
  refine integrable_finsetSum _ fun p hp => integrable_finsetSum _ fun q hq => ?_
  exact (integrable_product_four_of_distinct_pairs μ h₁ h₂
    ((mem_orderedOffDiagonalPairs p).1 hp) ((mem_orderedOffDiagonalPairs q).1 hq)).const_mul _

private theorem sum_pairing_weights (a : ι → ι → ℝ)
    (ha : ∀ i j, a i j = a j i) (v : ι → ℝ) {p : ι × ι} (hp : p ∈ orderedOffDiagonalPairs ι) :
    (∑ q ∈ orderedOffDiagonalPairs ι, (a p.1 p.2 * a q.1 q.2) *
      (if (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) then
        v p.1 * v p.2 else 0)) =
      2 * (a p.1 p.2)^2 * (v p.1 * v p.2) := by
  have hp' := orderedOffDiagonalPairs_swap_mem hp
  have hne : p ≠ p.swap := fun h => (mem_orderedOffDiagonalPairs p).1 hp (congrArg Prod.fst h)
  let c := (a p.1 p.2)^2 * (v p.1 * v p.2)
  have hterm (q : ι × ι) :
      (a p.1 p.2 * a q.1 q.2) *
        (if (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) then
          v p.1 * v p.2 else 0) =
        (if q = p then c else 0) + (if q = p.swap then c else 0) := by
    by_cases hqp : q = p
    · subst q
      simp [hne, c, pow_two]
    · by_cases hswap : q = p.swap
      · subst q
        simp [hne.symm, ← ha p.1 p.2, c, pow_two]
      · have h1 : ¬ (p.1 = q.1 ∧ p.2 = q.2) := by
          rintro ⟨h₁, h₂⟩
          exact hqp (Prod.ext h₁.symm h₂.symm)
        have h2 : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by
          rintro ⟨h₁, h₂⟩
          exact hswap (Prod.ext h₂.symm h₁.symm)
        simp [hqp, hswap, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [hp, hp', ite_true]
  dsimp [c]
  ring

/-- `tiestimateprobability2`: exact second moment for a real symmetric
off-diagonal quadratic sum under independent centered entries. -/
theorem integral_offDiagonalQuadratic_real_sq (a : ι → ι → ℝ) (ha : ∀ i j, a i j = a j i)
    (h₀ : ∀ i, ∫ x : ℝ, x ∂(μ i) = 0)
    (h₁ : ∀ i, Integrable (fun x : ℝ => x) (μ i))
    (h₂ : ∀ i, Integrable (fun x : ℝ => x^2) (μ i)) :
    (∫ x : ι → ℝ, offDiagonalQuadratic a x ^ 2 ∂(Measure.pi μ)) =
      2 * ∑ p ∈ orderedOffDiagonalPairs ι, (a p.1 p.2)^2 *
        ((∫ x : ℝ, x^2 ∂(μ p.1)) * (∫ x : ℝ, x^2 ∂(μ p.2))) := by
  let v i := ∫ x : ℝ, x^2 ∂(μ i)
  have hint (p q : ι × ι) (hp : p ∈ orderedOffDiagonalPairs ι) (hq : q ∈ orderedOffDiagonalPairs ι) :
      Integrable (fun x : ι → ℝ =>
        (a p.1 p.2 * a q.1 q.2) * (x p.1 * x p.2 * (x q.1 * x q.2))) (Measure.pi μ) :=
    (integrable_product_four_of_distinct_pairs μ h₁ h₂
      ((mem_orderedOffDiagonalPairs p).1 hp) ((mem_orderedOffDiagonalPairs q).1 hq)).const_mul _
  simp_rw [offDiagonalQuadratic_real_sq]
  rw [integral_finsetSum _ (fun p hp => integrable_finsetSum _ (fun q hq => hint p q hp hq)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ (fun q hq => hint p q hp hq)]
  calc
    _ = ∑ q ∈ orderedOffDiagonalPairs ι, (a p.1 p.2 * a q.1 q.2) *
        (if (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) then
          v p.1 * v p.2 else 0) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul, integral_product_four_of_centered_distinct_pairs μ h₀
        ((mem_orderedOffDiagonalPairs p).1 hp)]
    _ = _ := by rw [sum_pairing_weights a ha v hp]; ring

private theorem offDiagonalQuadratic_complex_norm_sq (a : ι → ι → ℂ) (x : ι → ℝ) :
    ‖offDiagonalQuadratic a x‖^2 =
      (offDiagonalQuadratic (fun i j => (a i j).re) x)^2 +
      (offDiagonalQuadratic (fun i j => (a i j).im) x)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [offDiagonalQuadratic, smul_eq_mul, pow_two]

/-- `tiestimateprobability2`: the squared complex norm is integrable with
only one-coordinate first and second moments. -/
theorem integrable_offDiagonalQuadratic_norm_sq (a : ι → ι → ℂ)
    (h₁ : ∀ i, Integrable (fun x : ℝ => x) (μ i))
    (h₂ : ∀ i, Integrable (fun x : ℝ => x^2) (μ i)) :
    Integrable (fun x : ι → ℝ => ‖offDiagonalQuadratic a x‖^2) (Measure.pi μ) := by
  simp_rw [offDiagonalQuadratic_complex_norm_sq]
  exact (integrable_offDiagonalQuadratic_real_sq μ _ h₁ h₂).add
    (integrable_offDiagonalQuadratic_real_sq μ _ h₁ h₂)

/-- `tiestimateprobability2`: the complex version has the same factor two
from the ordered-pair convention. -/
theorem integral_offDiagonalQuadratic_norm_sq (a : ι → ι → ℂ) (ha : ∀ i j, a i j = a j i)
    (h₀ : ∀ i, ∫ x : ℝ, x ∂(μ i) = 0)
    (h₁ : ∀ i, Integrable (fun x : ℝ => x) (μ i))
    (h₂ : ∀ i, Integrable (fun x : ℝ => x^2) (μ i)) :
    (∫ x : ι → ℝ, ‖offDiagonalQuadratic a x‖^2 ∂(Measure.pi μ)) =
      2 * ∑ p ∈ orderedOffDiagonalPairs ι, ‖a p.1 p.2‖^2 *
        ((∫ x : ℝ, x^2 ∂(μ p.1)) * (∫ x : ℝ, x^2 ∂(μ p.2))) := by
  simp_rw [offDiagonalQuadratic_complex_norm_sq]
  rw [integral_add (integrable_offDiagonalQuadratic_real_sq μ _ h₁ h₂)
    (integrable_offDiagonalQuadratic_real_sq μ _ h₁ h₂),
    integral_offDiagonalQuadratic_real_sq μ _ (fun i j => congrArg Complex.re (ha i j)) h₀ h₁ h₂,
    integral_offDiagonalQuadratic_real_sq μ _ (fun i j => congrArg Complex.im (ha i j)) h₀ h₁ h₂,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

end Coordinates

end LevyProbe
