module

public import Gaussian.DysonLogComposition
public import Gaussian.MatrixBrownianDysonRemainder

/-! The real matrix log-Vandermonde expansion on compact separated regions. -/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators

namespace LevyProbe

private theorem exists_pos_le_forall_fin {n : ℕ} (g : Fin n → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ r > 0, ∀ i, r ≤ g i := by
  classical
  let S := insert (1 : ℝ) (Finset.univ.image g)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hPos (r : ℝ) (hr : r ∈ S) : 0 < r := by
    rcases Finset.mem_insert.1 hr with rfl | hi
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hi
      exact hg i
  exact ⟨S.min' hS, hPos _ (Finset.min'_mem _ _),
    fun i => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

/-- Every eigenvalue gap on a compact simple region has a common positive lower bound. -/
theorem exists_pos_uniform_ascendingGOE_gap {n : ℕ} {K : Set (UpperEntries n)}
    (hK : IsCompact K) (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x)) :
    ∃ g > 0, ∀ x ∈ K, ∀ i j, i ≠ j → g ≤ |ascendingGOEEigenvalue x i - ascendingGOEEigenvalue x j| := by
  choose g hg hGap using fun i => exists_pos_uniform_ascendingGOE_rowGap hK hSimple i
  obtain ⟨r, hr, hrle⟩ := exists_pos_le_forall_fin g hg
  exact ⟨r, hr, fun x hx i j h => (hrle i).trans (hGap i x hx j h.symm)⟩

/-- The second-order log-Vandermonde expansion in upper matrix coordinates, uniformly on a
compact simple set, with an arbitrary little-oh coefficient in the squared increment norm. -/
theorem dysonLogVandermonde_matrix_localExpansion {n : ℕ}
    {K : Set (UpperEntries n)} (hK : IsCompact K)
    (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x)) = x →
      ∀ w : UpperEntries n, ‖w‖ < δ →
        let d := ascendingGOEEigenvalue x
        let W := symmetricFill ((orthogonalConjugation U).symm w)
        |dysonLogVandermonde (ascendingGOEEigenvalue (x+w)) - dysonLogVandermonde d -
          (∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) *
            (W i i + ∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j))) +
          (4 : ℝ)⁻¹ * (∑ i, ∑ j, ((W i i - W j j) / (d i - d j))^2)| ≤ ε * ‖w‖^2 := by
  classical
  obtain ⟨g, hg, hGap⟩ := exists_pos_uniform_ascendingGOE_gap hK hSimple
  let D : ℝ := (n : ℝ)^2
  let B : ℝ := (n : ℝ)*D^2*g⁻¹
  let E : ℝ := B+1
  let H : ℝ := D+E
  let A : ℝ := (n : ℝ)^2*g⁻¹
  let C₁ : ℝ := (n : ℝ)^2*(2/g)^3*H^3
  let C₂ : ℝ := (4 : ℝ)⁻¹ * ((n : ℝ)^2*((2*E/g)*(2*(H+D)/g)))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; linarith
  have hH : 0 < H := add_pos_of_nonneg_of_pos hD hE
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hA₁ : 0 < A+1 := by linarith
  have hC₀ : 0 < C₁+C₂+1 := by linarith
  let η : ℝ := min 1 (ε/(2*(A+1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη₁ : η ≤ 1 := min_le_left _ _
  choose ρ hρ hEig using fun i => ascendingGOEEigenvalue_perturbation_uniform_on_simple hK hSimple i hη
  obtain ⟨s, hs, hsle⟩ := exists_pos_le_forall_fin ρ hρ
  let δ := min s (min 1 (min (g/(4*H)) (ε/(2*(C₁+C₂+1)))))
  have hδ : 0 < δ := lt_min hs (lt_min zero_lt_one
    (lt_min (div_pos hg (by positivity)) (div_pos hε (by positivity))))
  refine ⟨δ, hδ, ?_⟩
  intro x hx U hU w hw d W
  let r := ‖w‖
  let v (i : Fin n) := W i i
  let a (i : Fin n) := ∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j)
  let h := ascendingGOEEigenvalue (x+w) - d
  have hr : 0 ≤ r := norm_nonneg _
  have hws : r < s := hw.trans_le (min_le_left _ _)
  have hwOne : r ≤ 1 := hw.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwGap : r < g/(4*H) :=
    hw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwCub : r < ε/(2*(C₁+C₂+1)) :=
    hw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hSeparation (i j : Fin n) (hij : i ≠ j) := hGap x hx i j hij
  have hWnorm : ‖(orthogonalConjugation U).symm w‖ ≤ D*r := by
    rw [← orthogonalConjugation_inv_apply]
    exact norm_orthogonalConjugation_le U⁻¹ w
  have hW (i j : Fin n) : |W i j| ≤ D*r :=
    (norm_le_pi_norm ((orthogonalConjugation U).symm w)
      (⟨(min i j, max i j), min_le_max⟩ : UpperIndex n)).trans hWnorm
  have hAnorm (i : Fin n) : |a i| ≤ B*r^2 := by
    unfold a
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |(W i j)^2 / (d i - d j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (D*r)^2*g⁻¹ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_div, abs_pow, div_eq_mul_inv]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hW i j) 2)
          (inv_anti₀ hg (hSeparation i j (Finset.ne_of_mem_erase hj).symm))
          (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _)
      _ ≤ ∑ _j : Fin n, (D*r)^2*g⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, B]; ring
  have hRem (i : Fin n) : |h i - (v i + a i)| ≤ η*r^2 := by
    have hi := hEig i x hx U hU w (hws.trans_le (hsle i))
    change |ascendingGOEEigenvalue (x+w) i - d i - v i - a i| ≤ η*r^2 at hi
    change |ascendingGOEEigenvalue (x+w) i - d i - (v i + a i)| ≤ η*r^2
    convert hi using 2 <;> ring
  have hVnorm : ‖v‖ ≤ D*r :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hW i i
  have hErrnorm : ‖h-v‖ ≤ E*r^2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change |h i-v i| ≤ E*r^2
    rw [show h i-v i = (h i-(v i+a i))+a i by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hRem i) (hAnorm i)).trans (by
      have h := mul_le_mul_of_nonneg_right hη₁ (sq_nonneg r)
      dsimp [E]
      linarith))
  have hr₂ : r^2 ≤ r := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hwOne)]
  have hHnorm : ‖h‖ ≤ H*r := by
    calc
      _ = ‖(h-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ ‖h-v‖+‖v‖ := norm_add_le _ _
      _ ≤ E*r^2+D*r := add_le_add hErrnorm hVnorm
      _ ≤ E*r+D*r := add_le_add (mul_le_mul_of_nonneg_left hr₂ hE.le) le_rfl
      _ = _ := by dsimp [H]; ring
  have hSmall : ‖h‖ ≤ g/4 := hHnorm.trans (by
    have hp := (lt_div_iff₀ (mul_pos (by norm_num : 0 < (4:ℝ)) hH)).1 hwGap
    nlinarith)
  have hComp := abs_dysonLogVandermonde_composedRemainder_le h v a hg
    hSeparation hSmall hRem
  have hSum : d+h = ascendingGOEEigenvalue (x+w) := by unfold h; abel
  rw [hSum] at hComp
  change _ ≤ ε*r^2
  apply hComp.trans
  have hTerm₁ : (n : ℝ)^2*(2/g)^3*‖h‖^3 ≤ C₁*r^3 := by
    calc
      _ ≤ (n : ℝ)^2*(2/g)^3*(H*r)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hHnorm 3) (by positivity)
      _ = _ := by dsimp [C₁]; ring
  have hTerm₂ : (4 : ℝ)⁻¹*((n : ℝ)^2*((2*‖h-v‖/g)*(2*(‖h‖+‖v‖)/g))) ≤ C₂*r^3 := by
    calc
      _ ≤ (4 : ℝ)⁻¹*((n : ℝ)^2*((2*(E*r^2)/g)*(2*(H*r+D*r)/g))) := by
        gcongr
      _ = _ := by dsimp [C₂]; ring
  have hEt : A*η ≤ ε/2 := by
    calc
      _ ≤ (A+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ ≤ (A+1)*(ε/(2*(A+1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA₁.le
      _ = _ := by field_simp
  have hCt : (C₁+C₂)*r ≤ ε/2 := by
    have hp := (lt_div_iff₀ (mul_pos (by norm_num : 0 < (2:ℝ)) hC₀)).1 hwCub
    calc
      _ ≤ (C₁+C₂+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr
      _ ≤ _ := by nlinarith
  apply (add_le_add (add_le_add hTerm₁ le_rfl) hTerm₂).trans
  change C₁*r^3 + A*(η*r^2) + C₂*r^3 ≤ _
  calc
    _ = ((C₁+C₂)*r + A*η)*r^2 := by ring
    _ ≤ (ε/2+ε/2)*r^2 := mul_le_mul_of_nonneg_right (add_le_add hCt hEt) (sq_nonneg r)
    _ = ε*r^2 := by ring

end LevyProbe
