module

public import Gaussian.WeakOffDiagonal
public import Gaussian.IsotropicSignWeights
public import Gaussian.GOEConditioning

/-! A diagonal-start Gaussian estimate for a fixed real direction and spectral parameter. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators

namespace LevyProbe

/-- Separate the true diagonal and the signed off-diagonal parts of the
directional resolvent. -/
theorem realRowQuadraticForm_eq_diag_add_weightedOffDiagonal {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (q : J → ℝ) :
    realRowQuadraticForm A q =
      (∑ i, ((q i^2 : ℝ) : ℂ)*A i i) + ∑ i, ∑ j, weightedOffDiagonal A q i j := by
  simp only [realRowQuadraticForm,dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hDiag : ((q i^2 : ℝ) : ℂ)*A i i =
      ∑ j, if i = j then ((q i^2 : ℝ) : ℂ)*A i i else 0 := by
    simp
  rw [hDiag,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp only [weightedOffDiagonal,Matrix.of_apply,ite_true,add_zero,Complex.ofReal_pow]
    ring
  · simp only [weightedOffDiagonal,Matrix.of_apply,ite_eq_right hij,zero_add]
    ring

/-- The pointwise relative isotropic estimate from a base event supplying
diagonal and Schur-linear control in the deterministic eigenbasis. -/
theorem measureReal_gaussianFrom_relativeDirectional_of_good {n : ℕ}
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (q : Fin n → ℝ) {s E η c L e : ℝ} (hs : 0 < s) (hη : 0 < η) (hc : 0 < c)
    (hL : 1 ≤ L) (he₁ : e ≤ 1) (w : ℂ) (hw : 0 < w.im) (hsv : c*s ≤ w.im)
    (G : Set (UpperEntries n)) (hG : MeasurableSet G) :
    let d := fun i => symmetricFill u i i
    let g := inversePole d w
    let τ := 16*L^2*s/((n : ℝ)*η)
    let K := Real.sqrt (256*L^2/c/((n : ℝ)*η))
    let m := ∑ i, ((q i^2 : ℝ) : ℂ)*g i
    2*τ/w.im ≤ 1/2 →
    (∀ y ∈ G, (∀ i, ‖diagonalResolvent y i E η-g i‖ ≤ e*(g i).im) ∧
      ∀ (i : Fin n) (j : {a : Fin n // a ≠ i}),
        ‖realRowLinearForm (fun k => minorResolvent y i E η j k) (fun k => symmetricFill y i k)‖ ≤
          (4*L)*Real.sqrt (s/(n : ℝ)*(minorResolvent y i E η j j).im/η)) →
    (gaussianFrom u s).real {y | (e+200000*L^2*K)*m.im < ‖realRowQuadraticForm
      (Matrix.of (fun i j => resolventEntry y i j E η)) q-m‖} ≤
      2*(gaussianFrom u s).real Gᶜ + 2*Real.exp (-L^2) := by
  intro d g τ K m hAbs hGood
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  let A (y : UpperEntries n) := Matrix.of (fun i j => resolventEntry y i j E η)
  let B := m.im
  let off (y : UpperEntries n) := ∑ i, ∑ j, weightedOffDiagonal (A y) q i j
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hg (i : Fin n) : 0 ≤ (g i).im := by
    change 0 ≤ (inversePole d w i).im
    rw [inversePole_im_eq_height_mul_normSq]
    exact mul_nonneg hw.le (Complex.normSq_nonneg _)
  have hIm : (∑ i, q i^2*(g i).im) = B := by
    simp only [B,m,Complex.im_sum,Complex.im_ofReal_mul]
  have hB : 0 ≤ B := by
    rw [← hIm]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hg i)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hK₂ : K^2 = 256*L^2/c/((n : ℝ)*η) := Real.sq_sqrt (by positivity)
  have hWeight (y : UpperEntries n) (hy : y ∈ G) :
      (∑ i, ∑ j, ‖weightedOffDiagonal (A y) q i j‖^2) ≤ (K*B)^2 := by
    have hA (i j : Fin n) (hij : i ≠ j) :
        ‖A y i j‖^2 ≤ K^2*(g i).im*(g j).im := by
      let j' : {a : Fin n // a ≠ i} := ⟨j,hij.symm⟩
      rw [hK₂]
      exact sq_norm_resolventEntry_le_im_inversePole_mul_im_inversePole u y i j'
        hs hη hc hL₀ w hw hsv
        (fun i => ((hGood y hy).1 i).trans ((mul_le_mul_of_nonneg_right he₁ (hg i)).trans_eq (one_mul _)))
        hAbs ((hGood y hy).2 i j')
    have hF := (sqrt_sum_norm_weightedOffDiagonal_sq_le (A y) q (fun i => (g i).im) hK hg hA).trans
      (le_of_eq (congrArg (fun u => K*u) hIm))
    have hs' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF 2
    rwa [Real.sq_sqrt (by positivity)] at hs'
  let F := {y | 200000*L^2*(K*B) < ‖off y‖}
  have hOff : μ.real F ≤ μ.real Gᶜ + 2*Real.exp (-L^2) :=
    measureReal_gaussianFrom_offDiagonalDirectional_le_of_good u hDiag s q E η hη.ne' G hG
      (mul_nonneg hK hB) hL hWeight
  have hIncl : {y | (e+200000*L^2*K)*B < ‖realRowQuadraticForm (A y) q-m‖} ⊆ Gᶜ ∪ F := by
    intro y hy
    by_contra h
    have hyG : y ∈ G := by
      by_contra hbad
      exact h (Or.inl hbad)
    have hOff' : ‖off y‖ ≤ 200000*L^2*(K*B) :=
      le_of_not_gt (fun ht => h (Or.inr ht))
    let m' := ∑ i, ((q i^2 : ℝ) : ℂ)*diagonalResolvent y i E η
    have hDiff : ‖m'-m‖ ≤ e*B := by
      unfold m' m
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      calc
        _ ≤ ∑ i, ‖((q i^2 : ℝ) : ℂ)*(diagonalResolvent y i E η-g i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, e*(q i^2*(g i).im) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
          exact (mul_le_mul_of_nonneg_left ((hGood y hyG).1 i) (sq_nonneg _)).trans_eq (by ring)
        _ = _ := by rw [← Finset.mul_sum,hIm]
    have hEq : realRowQuadraticForm (A y) q-m = (m'-m)+off y := by
      rw [realRowQuadraticForm_eq_diag_add_weightedOffDiagonal]
      change m'+off y-m = _
      ring
    have hAll := (norm_add_le (m'-m) (off y)).trans (add_le_add hDiff hOff')
    rw [← hEq] at hAll
    exact (not_lt_of_ge (hAll.trans_eq (by ring))) hy
  exact (measureReal_mono hIncl).trans ((measureReal_union_le _ _).trans
    ((add_le_add le_rfl hOff).trans_eq (by ring)))

end LevyProbe
