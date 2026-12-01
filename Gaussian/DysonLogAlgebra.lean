module

public import Gaussian.DysonOUGenerator

/-! Reciprocal-gap cancellation for the real Dyson log-Vandermonde drift. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private theorem cyclic_inverse_gap_products {a b c : ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (a - b)⁻¹ * (a - c)⁻¹ + (b - c)⁻¹ * (b - a)⁻¹ +
      (c - a)⁻¹ * (c - b)⁻¹ = 0 := by
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hbc,
    sub_ne_zero.mpr hbc.symm, sub_ne_zero.mpr hca, sub_ne_zero.mpr hca.symm]
  <;> ring

private theorem sum_three_rotate {ι : Type*} [Fintype ι] (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f j k i := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, f j k i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The square of the reciprocal-gap drift has no contribution from triples after summing
over the eigenvalue label. This is the cancellation for the real log-Vandermonde drift
in the normalization of LSY (2.10). -/
theorem sum_sq_dysonInverseGap {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : Function.Injective d) :
    (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹)^2) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, ((d i - d j)⁻¹)^2 := by
  let a (i j : ι) := (d i - d j)⁻¹
  let T (i j k : ι) := if j = k then 0 else a i j * a i k
  have hCycle (i j k : ι) : T i j k + T j k i + T k i j = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · simp [T, a]
    rcases eq_or_ne j k with rfl | hjk
    · simp [T, a]
    rcases eq_or_ne k i with rfl | hki
    · simp [T, a]
    simp only [T, if_neg hjk, if_neg hki, if_neg hij, a]
    exact cyclic_inverse_gap_products (fun h => hij (hd h)) (fun h => hjk (hd h))
      (fun h => hki (hd h))
  have hRotate₁ : (∑ i, ∑ j, ∑ k, T j k i) = ∑ i, ∑ j, ∑ k, T i j k :=
    sum_three_rotate T
  have hRotate₂ : (∑ i, ∑ j, ∑ k, T k i j) = ∑ i, ∑ j, ∑ k, T i j k :=
    (sum_three_rotate (fun i j k => T j k i)).trans hRotate₁
  have hTriple : (∑ i, ∑ j, ∑ k, T i j k) = 0 := by
    have h := congrArg (fun f : ι → ι → ι → ℝ => ∑ i, ∑ j, ∑ k, f i j k)
      (funext fun i => funext fun j => funext fun k => hCycle i j k)
    simp only [Finset.sum_add_distrib, Finset.sum_const_zero, hRotate₁, hRotate₂] at h
    linarith
  have hErase (f : ℝ → ℝ) (hf : f 0 = 0) (i : ι) :
      (∑ j ∈ Finset.univ.erase i, f (a i j)) = ∑ j, f (a i j) := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun j => f (a i j))
      (Finset.mem_univ i)
    simpa only [a, sub_self, inv_zero, hf, add_zero] using h
  have hSplit (i j : ι) :
      (∑ k, a i j * a i k) = a i j ^ 2 + ∑ k, T i j k := by
    have hPoint (k : ι) : a i j * a i k = (if j = k then a i j ^ 2 else 0) + T i j k := by
      by_cases h : j = k
      · subst k
        simp [T, pow_two]
      · simp [T, h]
    simp_rw [hPoint, Finset.sum_add_distrib]
    simp
  change (∑ i, (∑ j ∈ Finset.univ.erase i, a i j)^2) =
    ∑ i, ∑ j ∈ Finset.univ.erase i, (a i j)^2
  have hErase₁ (i : ι) : (∑ j ∈ Finset.univ.erase i, a i j) = ∑ j, a i j :=
    hErase id rfl i
  have hErase₂ (i : ι) :
      (∑ j ∈ Finset.univ.erase i, (a i j)^2) = ∑ j, (a i j)^2 :=
    hErase (fun z => z^2) (by simp) i
  simp_rw [hErase₁, hErase₂]
  calc
    _ = ∑ i, ∑ j, ∑ k, a i j * a i k := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = _ := by
      simp_rw [hSplit, Finset.sum_add_distrib]
      rw [hTriple, add_zero]

/-- The normalized drift and the negative logarithmic diffusion term cancel exactly. -/
theorem sum_dysonLog_drift_eq {n : ℕ} {d : Fin n → ℝ} (hd : Function.Injective d) :
    (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * dysonRepulsion d i) =
      (n : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, ((d i - d j)⁻¹)^2 := by
  simp_rw [dysonRepulsion, mul_left_comm _ ((n : ℝ)⁻¹), ← pow_two, ← Finset.mul_sum]
  rw [sum_sq_dysonInverseGap hd]

end LevyProbe
