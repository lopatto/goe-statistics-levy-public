module

public import Gaussian.TruncatedCauchyLabelShift
public import Gaussian.LSYFixedOriginAnnularGrid

/-! The selected homogeneous rows share one central scalar at microscopic ranks. -/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace LevyProbe

/-- The centered label coordinate uses the exact lattice displacement
with rank spacing (1/N). It is equally valid in a padded dimension. -/
theorem flatParticleGrid_centeredLabel_eq {n : ℕ} (origin j : Fin n) :
    flatParticleGrid (-(origin:ℝ)*(n:ℝ)⁻¹) (n:ℝ)⁻¹ j = ((j:ℝ)-(origin:ℝ))/(n:ℝ) := by
  simpa only [mul_one,div_one] using flatParticleGrid_fixedOrigin_eq origin j (1:ℝ)

/-- Restricting the actual initial displacement to the sampled near set
preserves the Lipschitz control for the combined Cauchy rows. -/
theorem exists_abs_truncatedCauchySelectedRow_sub_center_le {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ {n : ℕ} (time cutoff : ℝ≥0) (origin i : Fin n) (near : Finset (Fin n))
      (displacement : Fin n → ℝ) (W : ℝ),
      0 < time → time ≤ cutoff → (n:ℝ)⁻¹ ≤ (time:ℝ) → 0 ≤ W →
      (∀ j ∈ near, |displacement j| ≤ W) →
      let p := truncatedCauchyLabelDensity time ρ cutoff
      |(∑ j ∈ near, ((n:ℝ)⁻¹*p (((i:ℝ)-(j:ℝ))/(n:ℝ)))*displacement j)-
        (n:ℝ)⁻¹*(∑ j ∈ near, displacement j*p (((j:ℝ)-(origin:ℝ))/(n:ℝ)))| ≤
      C*W*|(i:ℝ)-(origin:ℝ)|/((n:ℝ)*(time:ℝ)) := by
  obtain ⟨C,hC,hShift⟩ := exists_abs_truncatedCauchyLabelSmoothing_sub_center_le hρ
  refine ⟨C,hC,?_⟩
  intro n time cutoff origin i near displacement W hTime hCut hMeshTime hW hDisp p
  classical
  let N := (n:ℝ)
  let mesh := N⁻¹
  let left := -(origin:ℝ)*mesh
  let grid := flatParticleGrid (n:=n) left mesh
  let x := ((i:ℝ)-(origin:ℝ))/N
  let amp (j : Fin n) := if j ∈ near then displacement j else 0
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt origin.isLt)
  have hAmp (j : Fin n) : |amp j| ≤ W := by
    by_cases hj : j ∈ near
    · simpa only [amp,ite_eq_left hj] using hDisp j hj
    · simpa only [amp,ite_eq_right hj,abs_zero] using hW
  have hGrid (j : Fin n) : grid j = ((j:ℝ)-(origin:ℝ))/N :=
    flatParticleGrid_centeredLabel_eq origin j
  have hArg (j : Fin n) : x-grid j = ((i:ℝ)-(j:ℝ))/N := by
    rw [hGrid]
    unfold x
    ring
  have hFilter (f : Fin n → ℝ) :
      (∑ j : Fin n, amp j*f j) = ∑ j ∈ near, displacement j*f j := by
    have hSet : Finset.univ.filter (fun j : Fin n => j ∈ near) = near := by ext j; simp
    simp_rw [amp,ite_mul,zero_mul,← Finset.sum_filter,hSet]
  have h := hShift n time cutoff left mesh W amp x hTime hCut (inv_nonneg.mpr hN.le) hMeshTime hW hAmp
  change |mesh*(∑ j : Fin n, amp j*p (x-grid j))-mesh*(∑ j : Fin n, amp j*p (grid j))| ≤ _ at h
  rw [hFilter (fun j => p (x-grid j)),hFilter (fun j => p (grid j))] at h
  simp_rw [hArg,hGrid] at h
  have he : (∑ j ∈ near, ((n:ℝ)⁻¹*p (((i:ℝ)-(j:ℝ))/(n:ℝ)))*displacement j) =
      mesh*(∑ j ∈ near, displacement j*p (((i:ℝ)-(j:ℝ))/N)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold mesh N
    ring
  rw [he]
  exact h.trans_eq (by unfold x; rw [abs_div,abs_of_pos hN,← mul_div_assoc,div_div])

/-- With the actual starting-displacement and microscopic observation
powers, the common-row replacement is already below the local spacing. -/
theorem abs_truncatedCauchySelectedRow_sub_center_power {n : ℕ} {ρ time cutoff : ℝ≥0}
    {origin i : Fin n} {near : Finset (Fin n)} {displacement : Fin n → ℝ} {C W₀ ω₁ ξ κ : ℝ}
    (hC : 0 ≤ C) (hW₀ : 0 ≤ W₀) (hTime : (time:ℝ) = (n:ℝ)^(ω₁-1))
    (hObs : |(i:ℝ)-(origin:ℝ)| ≤ (n:ℝ)^κ)
    (letBound : let p := truncatedCauchyLabelDensity time ρ cutoff
      |(∑ j ∈ near, ((n:ℝ)⁻¹*p (((i:ℝ)-(j:ℝ))/(n:ℝ)))*displacement j)-
        (n:ℝ)⁻¹*(∑ j ∈ near, displacement j*p (((j:ℝ)-(origin:ℝ))/(n:ℝ)))| ≤
      C*(W₀*(n:ℝ)^(ξ-1))*|(i:ℝ)-(origin:ℝ)|/((n:ℝ)*(time:ℝ))) :
    let p := truncatedCauchyLabelDensity time ρ cutoff
    |(∑ j ∈ near, ((n:ℝ)⁻¹*p (((i:ℝ)-(j:ℝ))/(n:ℝ)))*displacement j)-
      (n:ℝ)⁻¹*(∑ j ∈ near, displacement j*p (((j:ℝ)-(origin:ℝ))/(n:ℝ)))| ≤
      C*W₀*(n:ℝ)^(-1-(ω₁-ξ-κ)) := by
  intro p
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt origin.isLt)
  have hTimeN : N*(time:ℝ) = N^ω₁ := by
    rw [hTime,Real.rpow_sub hN,Real.rpow_one]
    field_simp
  refine letBound.trans ?_
  rw [hTimeN]
  calc
    _ ≤ (C*(W₀*N^(ξ-1))*N^κ)/N^ω₁ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hObs (by positivity)) (by positivity)
    _ = C*W₀*(N^(ξ-1)*N^κ/N^ω₁) := by ring
    _ = _ := by rw [← Real.rpow_add hN,← Real.rpow_sub hN]; congr 2; ring

end LevyProbe
