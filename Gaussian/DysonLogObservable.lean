module

public import Gaussian.DysonLogAlgebra

/-! The logarithmic observable and its real additive Dyson generator on a simple chamber. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LevyProbe

/-- One half of the ordered sum of logarithmic gaps, interpreted via the real logarithm. -/
def dysonLogVandermonde {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i, ∑ j, Real.log (d i - d j)

/-- The square of the Vandermonde, valid also on coincident configurations. -/
def dysonVandermondeSq {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, |d i - d j|

theorem continuous_dysonVandermondeSq (n : ℕ) : Continuous (dysonVandermondeSq (n := n)) := by
  unfold dysonVandermondeSq
  fun_prop

theorem dysonVandermondeSq_pos {n : ℕ} {d : Fin n → ℝ} (hd : Function.Injective d) :
    0 < dysonVandermondeSq d := by
  unfold dysonVandermondeSq
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hd h).symm)

theorem dysonVandermondeSq_eq_zero_of_not_injective {n : ℕ} {d : Fin n → ℝ}
    (hd : ¬ Function.Injective d) : dysonVandermondeSq d = 0 := by
  classical
  simp only [Function.Injective, not_forall, Classical.not_imp] at hd
  obtain ⟨i, j, he, hne⟩ := hd
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_univ j⟩)
  rw [he, sub_self, abs_zero]

theorem dysonLogVandermonde_eq_half_log_sq {n : ℕ} {d : Fin n → ℝ}
    (hd : Function.Injective d) : dysonLogVandermonde d = (2 : ℝ)⁻¹ * Real.log (dysonVandermondeSq d) := by
  have hGap (i j : Fin n) (hj : j ∈ Finset.univ.erase i) : |d i - d j| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hd h).symm)
  unfold dysonLogVandermonde dysonVandermondeSq
  rw [Real.log_prod fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => hGap i j hj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_prod (hGap i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp [Real.log_abs]

private def gapCLM {n : ℕ} (i j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)

private theorem gapCLM_apply {n : ℕ} (i j : Fin n) (v : Fin n → ℝ) :
    gapCLM i j v = v i - v j := by simp [gapCLM]

private theorem sum_erase_inverse_gap {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) = ∑ j, (d i - d j)⁻¹ := by
  simpa only [sub_self, inv_zero, add_zero] using
    Finset.sum_erase_add (s := Finset.univ) (f := fun j => (d i - d j)⁻¹) (Finset.mem_univ i)

private theorem sum_erase_inverse_gap_sq {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, ((d i - d j)⁻¹)^2) = ∑ j, ((d i - d j)⁻¹)^2 := by
  simpa using
    Finset.sum_erase_add (s := Finset.univ) (f := fun j => ((d i - d j)⁻¹)^2) (Finset.mem_univ i)

private theorem half_sum_gap_direction {n : ℕ} (d v : Fin n → ℝ) :
    (2 : ℝ)⁻¹ * (∑ i, ∑ j, (d i - d j)⁻¹ * (v i - v j)) =
      ∑ i, (∑ j, (d i - d j)⁻¹) * v i := by
  let a (i j : Fin n) := (d i - d j)⁻¹
  change _ * (∑ i, ∑ j, a i j * (v i - v j)) = ∑ i, (∑ j, a i j) * v i
  have hFlip : (∑ i, ∑ j, a i j * v j) = -(∑ i, ∑ j, a i j * v i) := by
    calc
      _ = ∑ j, ∑ i, a i j * v j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(a j i * v j) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have ha : a i j = - a j i := by
          simp only [a, ← inv_neg]
          congr 1
          ring
        rw [ha, neg_mul]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hFlip]
  ring

/-- The ordered linear logarithmic perturbation is the reciprocal-gap pairing. -/
theorem half_sum_dysonLog_gap_direction {n : ℕ} (d v : Fin n → ℝ) :
    (2 : ℝ)⁻¹ * (∑ i, ∑ j, (v i - v j) / (d i - d j)) =
      ∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * v i := by
  have h := half_sum_gap_direction d v
  simpa only [div_eq_mul_inv, mul_comm (v _ - v _), sum_erase_inverse_gap] using h

/-- The derivative of the log-Vandermonde is the reciprocal-gap drift before normalization. -/
theorem hasFDerivAt_dysonLogVandermonde {n : ℕ} {d : Fin n → ℝ}
    (hd : Function.Injective d) :
    HasFDerivAt dysonLogVandermonde
      (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) d := by
  have hPair (i j : Fin n) :
      HasFDerivAt (fun v : Fin n → ℝ => Real.log (v i - v j))
        ((d i - d j)⁻¹ • gapCLM i j) d := by
    by_cases h : i = j
    · subst j
      simpa only [sub_self, inv_zero, zero_smul, Real.log_zero] using
        hasFDerivAt_const (c := (0 : ℝ)) (x := d)
    · have hgap := (gapCLM i j).hasFDerivAt (x := d)
      have hne : gapCLM i j d ≠ 0 := by
        rw [gapCLM_apply]
        exact sub_ne_zero.mpr fun he => h (hd he)
      simpa only [gapCLM_apply] using hgap.log hne
  have hRow (i : Fin n) := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hPair i j
  have hSum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hRow i
  have h := hSum.const_smul (2 : ℝ)⁻¹
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, sum_erase_inverse_gap, gapCLM_apply]
    exact (half_sum_gap_direction d v).symm

/-- The coordinate derivative used by the real Dyson generator. -/
theorem pderiv_dysonLogVandermonde {n : ℕ} {d : Fin n → ℝ} (hd : Function.Injective d)
    (i : Fin n) : Rigidity.pderiv i dysonLogVandermonde d =
      ∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹ := by
  rw [Rigidity.pderiv, (hasFDerivAt_dysonLogVandermonde hd).fderiv]
  simp [ContinuousLinearMap.sum_apply, Pi.single_apply, mul_ite]

/-- The second derivative in the same eigenvalue coordinate is the negative squared gap sum. -/
theorem pderiv_pderiv_dysonLogVandermonde {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d)
    (i : Fin n) : Rigidity.pderiv i (Rigidity.pderiv i dysonLogVandermonde) d =
      -(∑ j ∈ Finset.univ.erase i, ((d i - d j)⁻¹)^2) := by
  have hEv : Rigidity.pderiv i dysonLogVandermonde =ᶠ[𝓝 d]
      fun v => ∑ j ∈ Finset.univ.erase i, (v i - v j)⁻¹ := by
    filter_upwards [(Rigidity.isOpen_chamber n).mem_nhds hd] with v hv
    exact pderiv_dysonLogVandermonde (show StrictMono v from hv).injective i
  have hGap (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      HasFDerivAt (fun v : Fin n → ℝ => (v i - v j)⁻¹)
        ((-((d i - d j)⁻¹)^2) • gapCLM i j) d := by
    have hne : gapCLM i j d ≠ 0 := by
      rw [gapCLM_apply]
      exact sub_ne_zero.mpr fun he => (Finset.ne_of_mem_erase hj) (hd.injective he).symm
    have h := (hasDerivAt_inv hne).comp_hasFDerivAt d (gapCLM i j).hasFDerivAt
    have hfun : (fun v : Fin n → ℝ => (v i - v j)⁻¹) =
        (fun y : ℝ => y⁻¹) ∘ gapCLM i j := by
      funext v
      simp only [Function.comp_apply, gapCLM_apply]
    rw [hfun]
    simpa only [gapCLM_apply, inv_pow] using h
  have hSum := HasFDerivAt.fun_sum (u := Finset.univ.erase i) hGap
  rw [Rigidity.pderiv, hEv.fderiv_eq, hSum.fderiv]
  rw [ContinuousLinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne := Finset.ne_of_mem_erase hj
  simp [ContinuousLinearMap.sum_apply, Pi.single_apply, gapCLM_apply, hne, hne.symm]

/-- The real additive Dyson generator annihilates the logarithm on the ordered chamber. -/
theorem additiveDysonGen_dysonLogVandermonde_eq_zero {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d) :
    additiveDysonGen n dysonLogVandermonde d = 0 := by
  unfold additiveDysonGen
  simp_rw [pderiv_pderiv_dysonLogVandermonde hd, pderiv_dysonLogVandermonde hd.injective]
  have hSwap : (∑ i, dysonRepulsion d i * ∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) =
      ∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) * dysonRepulsion d i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hSwap, sum_dysonLog_drift_eq hd.injective, Finset.sum_neg_distrib, mul_neg, neg_add_cancel]

end LevyProbe
