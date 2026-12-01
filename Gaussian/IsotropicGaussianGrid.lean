module

public import Gaussian.IsotropicGaussianPoint
public import Gaussian.DiagonalDirection

/-! Combine the weak diagonal and conditional linear events for isotropic spectral-grid bounds. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- The relative directional estimate on a general finite grid. The diagonal
law controls the common bad event and a finite union controls the remaining tests. -/
theorem measureReal_gaussianFrom_relativeDirectional_on_grid {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (q : Fin n → ℝ) {s c L p : ℝ} (hs : 0 < s) (hc : 0 < c) (hL : 1 ≤ L)
    {J : Type*} [Fintype J] (E η e R : J → ℝ)
    (hη : ∀ j, 0 < η j) :
    let d := fun i => symmetricFill u i i
    let w := fun j => subordinatePoint u s (E j) (η j)
    let g := fun j => inversePole d (w j)
    let K := fun j => Real.sqrt (256*L^2/c/((n : ℝ)*η j))
    (∀ j, c ≤ (freeStieltjes u s (E j) (η j)).im ∧ e j ≤ 1 ∧ K j ≤ 1 ∧
      e j+200000*L^2*K j ≤ R j) →
    (gaussianFrom u s).real {y | ∃ j i, e j*(g j i).im <
      ‖diagonalResolvent y i (E j) (η j)-g j i‖} ≤ p →
    (gaussianFrom u s).real {y | ∃ j,
      R j*(comparisonQuadraticForm u s (E j) (η j) q).im <
      ‖directionalResolvent y (E j) (η j) q-comparisonQuadraticForm u s (E j) (η j) q‖} ≤
      (Fintype.card J : ℝ)*(2*(p+(n : ℝ)^2*4*Real.exp (-L^2))+2*Real.exp (-L^2)) := by
  intro d w g K hParam hWeak
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let N := (n : ℝ)
  let Lgood (j : J) := gaussianLinearWardGood (n := n) s (E j) (η j) L
  let Dgood (j : J) := {y | ∀ i, ‖diagonalResolvent y i (E j) (η j)-g j i‖ ≤ e j*(g j i).im}
  let F (j : J) := {y | R j*(comparisonQuadraticForm u s (E j) (η j) q).im <
      ‖directionalResolvent y (E j) (η j) q-comparisonQuadraticForm u s (E j) (η j) q‖}
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hDmeas (j : J) : MeasurableSet (Dgood j) := by
    unfold Dgood
    simp_rw [← Set.iInter_ofPred]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le ((continuous_resolventEntry i i (E j) (η j) (hη j).ne').measurable.sub_const _).norm
      measurable_const
  have hDprob (j : J) : μ.real (Dgood j)ᶜ ≤ p := by
    refine (measureReal_mono ?_).trans hWeak
    intro y hy
    simp only [Dgood,mem_compl_iff,mem_ofPred_eq,not_forall,not_le] at hy
    obtain ⟨i,hi⟩ := hy
    exact ⟨j,i,hi⟩
  have hP (j : J) : μ.real (F j) ≤ 2*(p+N^2*4*Real.exp (-L^2))+2*Real.exp (-L^2) := by
    obtain ⟨hLow,he,hK,hR⟩ := hParam j
    let G := Dgood j ∩ Lgood j
    let m := ∑ i, ((q i^2 : ℝ) : ℂ)*g j i
    have hG : MeasurableSet G := (hDmeas j).inter
      (measurableSet_gaussianLinearWardGood (hη j).ne')
    have hHeight : c*s ≤ (w j).im := by
      unfold w
      rw [subordinatePoint_im]
      have h := mul_le_mul_of_nonneg_left hLow hs.le
      nlinarith only [h,hη j]
    have hw : 0 < (w j).im := (mul_pos hc hs).trans_le hHeight
    have hW : 2*(16*L^2*s/(N*η j))/(w j).im ≤ 1/2 := by
      have hScale : s/(w j).im ≤ 1/c := by
        rw [div_le_div_iff₀ hw hc]
        simpa only [mul_comm,mul_one,one_mul] using hHeight
      have hηj := hη j
      have hSq : (K j)^2 = 256*L^2/c/(N*η j) := Real.sq_sqrt (by positivity)
      have hSq₁ : (K j)^2 ≤ 1 := by
        have h := pow_le_pow_left₀ (show 0 ≤ K j from Real.sqrt_nonneg _) hK 2
        simpa only [one_pow] using h
      calc
        _ = (32*L^2/(N*η j))*(s/(w j).im) := by ring
        _ ≤ (32*L^2/(N*η j))*(1/c) := mul_le_mul_of_nonneg_left hScale (by positivity)
        _ = (K j)^2/8 := by rw [hSq]; ring
        _ ≤ _ := by linarith only [hSq₁]
    have hIm : 0 ≤ m.im := by
      unfold m
      simp only [Complex.im_sum,Complex.im_ofReal_mul]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_
      change 0 ≤ (inversePole d (w j) i).im
      rw [inversePole_im_eq_height_mul_normSq]
      exact mul_nonneg hw.le (Complex.normSq_nonneg _)
    have hGprob : μ.real Gᶜ ≤ p+N^2*4*Real.exp (-L^2) := by
      unfold G
      rw [Set.compl_inter]
      exact (measureReal_union_le _ _).trans (add_le_add (hDprob j)
        (measureReal_gaussianLinearWardGood_compl_le u hDiag hs (E j) (hη j) hL₀))
    have hPoint := measureReal_gaussianFrom_relativeDirectional_of_good
      u hDiag q hs (hη j) hc hL he (w j) hw hHeight G hG hW
      (fun _ hy => ⟨hy.1,hy.2⟩)
    have hComp : comparisonQuadraticForm u s (E j) (η j) q = m :=
      comparisonQuadraticForm_diagonal_eq_inversePole hn u hDiag hs.le (hη j) q
    have hSub : F j ⊆ {y | (e j+200000*L^2*K j)*m.im <
        ‖realRowQuadraticForm (Matrix.of (fun i k => resolventEntry y i k (E j) (η j))) q-m‖} := by
      intro y hy
      change R j*(comparisonQuadraticForm u s (E j) (η j) q).im <
        ‖directionalResolvent y (E j) (η j) q-comparisonQuadraticForm u s (E j) (η j) q‖ at hy
      rw [hComp,directionalResolvent_eq_realRowQuadraticForm] at hy
      exact (mul_le_mul_of_nonneg_right hR hIm).trans_lt hy
    exact ((measureReal_mono hSub).trans hPoint).trans
      (add_le_add (mul_le_mul_of_nonneg_left hGprob (by norm_num)) le_rfl)
  have hEq : {y | ∃ j, y ∈ F j} = ⋃ j, F j := by
    ext y
    simp
  change μ.real {y | ∃ j, y ∈ F j} ≤ _
  rw [hEq]
  exact ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun j _ => hP j)).trans_eq (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end LevyProbe
