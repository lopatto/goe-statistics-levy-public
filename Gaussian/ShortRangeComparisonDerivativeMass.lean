module

public import Gaussian.ShortRangeComparisonCauchyNorms
public import Gaussian.TruncatedCauchyFiniteSmoothingTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Counting derivative mass from the rigid core and the far cutoff profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- An absolute bound outside the rigid core can be added to a local
physical-mesh bound to give the normalized full counting mass. -/
theorem sum_scaled_abs_le_of_mesh_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    (core : Finset ι) (f : ι → ℝ) {scale mesh density inside outside : ℝ}
    (hScale : 0 ≤ scale) (hDensity : 0 ≤ density) (hNormalize : scale = density*mesh)
    (hCount : scale*(Fintype.card ι:ℝ) ≤ 1) (hOutside : 0 ≤ outside)
    (hCore : mesh*(∑ i ∈ core, |f i|) ≤ inside) (hFar : ∀ i ∉ core, |f i| ≤ outside) :
    scale*(∑ i, |f i|) ≤ density*inside+outside := by
  let rest := Finset.univ \ core
  have hRest (i : ι) (hi : i ∈ rest) : |f i| ≤ outside :=
    hFar i (Finset.mem_sdiff.mp hi).2
  have hCountRest : scale*(rest.card:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ rest) hScale).trans hCount
  have hFarMass : scale*(∑ i ∈ rest, |f i|) ≤ outside := by
    calc
      _ ≤ scale*(∑ _i ∈ rest, outside) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hRest) hScale
      _ = (scale*(rest.card:ℝ))*outside := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ 1*outside := mul_le_mul_of_nonneg_right hCountRest hOutside
      _ = _ := one_mul _
  have hCoreMass : scale*(∑ i ∈ core, |f i|) ≤ density*inside := by
    rw [hNormalize,mul_assoc]
    exact mul_le_mul_of_nonneg_left hCore hDensity
  have hSum : (∑ i ∈ rest, |f i|)+(∑ i ∈ core, |f i|) = ∑ i, |f i| := by
    exact Finset.sum_sdiff (Finset.subset_univ core)
  rw [← hSum,mul_add]
  calc
    _ ≤ outside+density*inside := add_le_add hFarMass hCoreMass
    _ = _ := add_comm ..

/-- A polynomially small source mass outside the inner block gives a
polynomially small spatial derivative beyond the larger observation block.
The cutoff scale and the separation are in physical coordinates. -/
theorem exists_abs_iteratedDeriv_truncatedCauchyGridSmoothing_le_far_of_weight_tail
    {density : ℝ≥0} (hDensity : 0 < density) {ε W : ℝ} (hε : 0 < ε) (hW : 0 ≤ W)
    (D₁ D₂ : ℝ) (k : ℕ) :
    ∃ K > 0, ∀ {n : ℕ} (nearby : Finset (Fin n)) (w : Fin n → ℝ) (origin mesh N : ℝ)
      (time cutoff : ℝ≥0) (x : ℝ),
      1 ≤ N → N^(-D₁) ≤ (time:ℝ) → time ≤ cutoff → cutoff ≤ 1 → 0 ≤ mesh →
      (∀ j, 0 ≤ w j) → mesh*(∑ j, w j) ≤ W →
      mesh*(∑ j ∈ Finset.univ \ nearby, w j) ≤ N^(-(D₂+D₁*((k+1:ℕ):ℝ))) →
      (∀ j ∈ nearby, N^ε*(cutoff:ℝ) ≤ |x-flatParticleGrid origin mesh j|) →
      |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff origin mesh w) x| ≤ K*N^(-D₂) := by
  obtain ⟨A,B,hA,hB,hTail⟩ := exists_abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le_power_tail
    (ι := Unit) hDensity hε D₁ D₂ k
  refine ⟨A*W+B,by positivity,?_⟩
  intro n nearby w origin mesh N time cutoff x hN hEarly hCutoff hCutoff₁ hMesh hWeights hMass hFarMass hSep
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hAbs (sites : Finset (Fin n)) : (∑ j ∈ sites, |mesh*w j|) = mesh*(∑ j ∈ sites, w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (mul_nonneg hMesh (hWeights j))
  have hNear : (∑ j ∈ nearby, |mesh*w j|) ≤ W := by
    rw [hAbs nearby]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ nearby) (fun j _ _ => hWeights j)) hMesh).trans hMass
  have hFar : (∑ j ∈ Finset.univ \ nearby, |mesh*w j|) ≤ N^(-(D₂+D₁*((k+1:ℕ):ℝ))) := by
    rw [hAbs]
    exact hFarMass
  have hTime : 0 < time := by exact_mod_cast (Real.rpow_pos_of_pos hN₀ (-D₁)).trans_le hEarly
  let oneSite : Finset Unit := {()}
  let derivative := iteratedDeriv k (truncatedCauchyLebesgueDensity time density cutoff)
  have hOne : truncatedCauchyFiniteSmoothing oneSite (fun _ => 0) (fun _ => 1) time density cutoff =
      truncatedCauchyLebesgueDensity time density cutoff := by
    funext z
    simp only [truncatedCauchyFiniteSmoothing,oneSite,Finset.sum_singleton,sub_zero,one_mul]
  have hPointNear (y : ℝ) (hy : N^ε*(cutoff:ℝ) ≤ |y|) : |derivative y| ≤ A*N^(-D₂) := by
    have h := hTail oneSite oneSite (fun _ => 0) (fun _ => 1) N time cutoff y
      (Finset.Subset.refl _) hN hEarly hCutoff hCutoff₁ (fun _ _ => by simpa only [sub_zero] using hy)
    simpa only [hOne,derivative,Finset.sdiff_self,Finset.sum_empty,mul_zero,add_zero,
      oneSite,Finset.sum_singleton,abs_one,mul_one] using h
  have hPointAll (y : ℝ) : |derivative y| ≤ B*N^(D₁*((k+1:ℕ):ℝ)) := by
    have h := hTail oneSite ∅ (fun _ => 0) (fun _ => 1) N time cutoff y
      (Finset.empty_subset _) hN hEarly hCutoff hCutoff₁ (by simp)
    simpa only [hOne,derivative,Finset.sdiff_empty,Finset.sum_empty,mul_zero,zero_add,
      oneSite,Finset.sum_singleton,abs_one,mul_one] using h
  let terms (j : Fin n) := (mesh*w j)*derivative (x-flatParticleGrid origin mesh j)
  have hPart (sites : Finset (Fin n)) {M : ℝ}
      (h : ∀ j ∈ sites, |derivative (x-flatParticleGrid origin mesh j)| ≤ M) :
      |∑ j ∈ sites, terms j| ≤ M*(∑ j ∈ sites, |mesh*w j|) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    unfold terms
    rw [abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)
  have hBound : |iteratedDeriv k (truncatedCauchyGridSmoothing time density cutoff origin mesh w) x| ≤
      (A*N^(-D₂))*(∑ j ∈ nearby, |mesh*w j|) +
      (B*N^(D₁*((k+1:ℕ):ℝ)))*(∑ j ∈ Finset.univ \ nearby, |mesh*w j|) := by
    unfold truncatedCauchyGridSmoothing
    rw [iteratedDeriv_truncatedCauchyFiniteSmoothing _ _ _ hTime hDensity (hTime.trans_le hCutoff)]
    change |∑ j, terms j| ≤ _
    rw [← Finset.sum_sdiff (Finset.subset_univ nearby)]
    refine (abs_add_le _ _).trans ((add_le_add (hPart _ (fun j _ => hPointAll _))
      (hPart _ (fun j hj => hPointNear _ (hSep j hj)))).trans_eq (add_comm _ _))
  refine hBound.trans ?_
  calc
    _ ≤ (A*N^(-D₂))*W + (B*N^(D₁*((k+1:ℕ):ℝ)))*N^(-(D₂+D₁*((k+1:ℕ):ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hNear (by positivity)) (mul_le_mul_of_nonneg_left hFar (by positivity))
    _ = (A*W)*N^(-D₂)+B*N^(-D₂) := by
      rw [mul_assoc B,← Real.rpow_add hN₀,show D₁*((k+1:ℕ):ℝ) + -(D₂+D₁*((k+1:ℕ):ℝ)) = -D₂ by ring]
      ring
    _ = _ := by ring

end LevyProbe
