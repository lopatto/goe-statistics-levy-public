module

public import Gaussian.TruncatedCauchyLabelDensity
public import Gaussian.TruncatedCauchyGridProfile

/-! Replacing an index window by a smooth cutoff in the label shift. -/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace LevyProbe

/-- The label density has discrete tail mass of order `time/(mesh*radius)`
away from its center on the flat label grid. -/
theorem exists_mesh_mul_sum_truncatedCauchyLabelDensity_tail_le {density : ℝ≥0}
    (hDensity : 0 < density) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (time cutoff : ℝ≥0) (mesh : ℝ) (center : Fin n) (radius : ℕ),
      0 < time → time ≤ cutoff → 0 < mesh → 0 < radius →
      mesh*(∑ j ∈ Finset.univ.filter (fun j : Fin n => radius < Nat.dist center.val j.val),
        truncatedCauchyLabelDensity time density cutoff
          (flatParticleGrid 0 mesh j-flatParticleGrid 0 mesh center)) ≤
        C*(time : ℝ)/(mesh*(radius : ℝ)) := by
  obtain ⟨C₀, hC₀, hProfile⟩ := exists_truncatedCauchyLabelDensity_le_time_profile hDensity
  refine ⟨2*C₀, by positivity, ?_⟩
  intro n time cutoff mesh center radius hTime hTimeCutoff hMesh hRadius
  let A := Finset.univ.filter (fun j : Fin n => radius < Nat.dist center.val j.val)
  let z (j : Fin n) := flatParticleGrid 0 mesh j-flatParticleGrid 0 mesh center
  let w (j : Fin n) := ((Nat.dist center.val j.val : ℝ)^2)⁻¹
  have hPoint (j : Fin n) (hj : j ∈ A) : truncatedCauchyLabelDensity time density cutoff (z j) ≤
      (C₀*(time : ℝ)/mesh^2)*w j := by
    have hd : 0 < Nat.dist center.val j.val := hRadius.trans (Finset.mem_filter.mp hj).2
    have hd' : 0 < (Nat.dist center.val j.val : ℝ) := by exact_mod_cast hd
    have hDist : |z j| = mesh*(Nat.dist center.val j.val : ℝ) := by
      rw [Nat.dist_comm center.val j.val]
      exact abs_flatParticleGrid_sub 0 mesh hMesh.le j center
    have hSq : (z j)^2 = mesh^2*(Nat.dist center.val j.val : ℝ)^2 := by
      rw [← sq_abs, hDist, mul_pow]
    have hz : 0 < (z j)^2 := by rw [hSq]; positivity
    calc
      _ ≤ C₀*(time : ℝ)/((z j)^2+(time : ℝ)^2) :=
        hProfile time cutoff (z j) hTime hTimeCutoff
      _ ≤ C₀*(time : ℝ)/(z j)^2 := div_le_div_of_nonneg_left (by positivity) hz
        (le_add_of_nonneg_right (sq_nonneg (time : ℝ)))
      _ = _ := by
        dsimp only [w]
        simp only [hSq, div_eq_mul_inv, mul_inv]
        ring
  change mesh*(∑ j ∈ A, truncatedCauchyLabelDensity time density cutoff (z j)) ≤ _
  calc
    _ ≤ mesh*(∑ j ∈ A, (C₀*(time : ℝ)/mesh^2)*w j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPoint) hMesh.le
    _ = (C₀*(time : ℝ)/mesh)*(∑ j ∈ A, w j) := by
      rw [← Finset.mul_sum]
      field_simp [hMesh.ne']
    _ ≤ (C₀*(time : ℝ)/mesh)*(2/(radius : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_sq_dist_gt_le center hRadius) (by positivity)
    _ = _ := by ring

/-- `universalityperturbation2`: replacing a sharp index window by a smooth
cutoff changes the label shift by at most the amplitude bound times the
profile mass outside the inner window, as in LSY v4 (7.10). -/
theorem exists_abs_truncatedCauchyLabelWindow_sub_cutoff_le {density : ℝ≥0}
    (hDensity : 0 < density) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (time cutoff : ℝ≥0) (mesh W : ℝ) (center : Fin n)
      (inner outer : ℕ) (χ : ℝ → ℝ) (amplitude : Fin n → ℝ),
      0 < time → time ≤ cutoff → 0 < mesh → 0 ≤ W → 0 < inner → inner ≤ outer →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      let z (j : Fin n) := flatParticleGrid 0 mesh j-flatParticleGrid 0 mesh center
      (∀ j, Nat.dist center.val j.val ≤ inner → χ (z j) = 1) →
      (∀ j, outer < Nat.dist center.val j.val → χ (z j) = 0) →
      (∀ j, Nat.dist center.val j.val ≤ outer → |amplitude j| ≤ W) →
      |mesh*(∑ j ∈ Finset.univ.filter (fun j : Fin n => Nat.dist center.val j.val ≤ outer),
          amplitude j*truncatedCauchyLabelDensity time density cutoff (z j))-
        mesh*(∑ j : Fin n, χ (z j)*amplitude j*truncatedCauchyLabelDensity time density cutoff (z j))| ≤
        C*W*(time : ℝ)/(mesh*(inner : ℝ)) := by
  obtain ⟨C, hC, hTail⟩ := exists_mesh_mul_sum_truncatedCauchyLabelDensity_tail_le hDensity
  refine ⟨C, hC, ?_⟩
  intro n time cutoff mesh W center inner outer χ amplitude hTime hTimeCutoff hMesh hW hInner hOrder hRange
  dsimp only
  intro hOne hZero hAmp
  let z (j : Fin n) := flatParticleGrid 0 mesh j-flatParticleGrid 0 mesh center
  let p := truncatedCauchyLabelDensity time density cutoff
  let dist (j : Fin n) := Nat.dist center.val j.val
  let A := Finset.univ.filter (fun j : Fin n => inner < dist j)
  let difference (j : Fin n) := (if dist j ≤ outer then amplitude j*p (z j) else 0)-χ (z j)*amplitude j*p (z j)
  have hCutoff := hTime.trans_le hTimeCutoff
  have hp₀ := (truncatedCauchyLabelDensity_mass hTime hDensity hCutoff).1
  have hPoint (j : Fin n) : |difference j| ≤ if inner < dist j then W*p (z j) else 0 := by
    by_cases hNear : dist j ≤ inner
    · dsimp only [difference]
      rw [ite_eq_left (hNear.trans hOrder), ite_eq_right (not_lt.mpr hNear), hOne j hNear, one_mul, sub_self, abs_zero]
    · rw [ite_eq_left (lt_of_not_ge hNear)]
      by_cases hInside : dist j ≤ outer
      · have hCut := hRange (z j)
        have hDifference : difference j = (1-χ (z j))*amplitude j*p (z j) := by
          dsimp only [difference]
          rw [ite_eq_left hInside]
          ring
        rw [hDifference, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hCut.2), abs_of_nonneg (hp₀ _)]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hCut.1])).trans (hAmp j hInside)) (hp₀ _)
      · dsimp only [difference]
        rw [ite_eq_right hInside, hZero j (lt_of_not_ge hInside), zero_mul, zero_mul, sub_zero, abs_zero]
        exact mul_nonneg hW (hp₀ _)
  have hSum : |∑ j : Fin n, difference j| ≤ W*(∑ j ∈ A, p (z j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, show (∑ j ∈ A, W*p (z j)) =
      ∑ j : Fin n, if inner < dist j then W*p (z j) else 0 from
        Finset.sum_filter (fun j : Fin n => inner < dist j) (fun j => W*p (z j))]
    exact Finset.sum_le_sum fun j _ => hPoint j
  change |mesh*(∑ j ∈ Finset.univ.filter (fun j : Fin n => dist j ≤ outer), amplitude j*p (z j))-
    mesh*(∑ j : Fin n, χ (z j)*amplitude j*p (z j))| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hMesh.le, Finset.sum_filter, ← Finset.sum_sub_distrib]
  change mesh*|∑ j : Fin n, difference j| ≤ _
  calc
    _ ≤ mesh*(W*(∑ j ∈ A, p (z j))) := mul_le_mul_of_nonneg_left hSum hMesh.le
    _ = W*(mesh*(∑ j ∈ A, p (z j))) := by ring
    _ ≤ W*(C*(time : ℝ)/(mesh*(inner : ℝ))) :=
      mul_le_mul_of_nonneg_left (hTail n time cutoff mesh center inner hTime hTimeCutoff hMesh hInner) hW
    _ = _ := by ring

end LevyProbe
