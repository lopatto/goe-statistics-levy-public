module

public import Limiting.AngularGrid
public import Limiting.AngularWeightedAverage
import EntryLaw.WeightedGaussian

/-! A finite net turns the frozen scalar Gaussian estimates into a uniform weighted estimate. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

/-- The centered Gaussian absolute-power marks. -/
def centeredGaussianPower (α : ℝ) (x : ℝ) : ℝ :=
  |x| ^ α - ∫ y : ℝ, |y| ^ α ∂gaussianReal 0 1

private theorem sum_norm_centeredGaussianPower_le {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (hDim : Fintype.card ι ≤ N) (α : ℝ)
    (g : ι → ℝ) {L : ℝ}
    (hL : |(∑ j, centeredGaussianPower α (g j)) / (N : ℝ)| ≤ L) :
    (∑ j, ‖(centeredGaussianPower α (g j) : ℂ)‖) / (N : ℝ) ≤
      2 * (∫ y : ℝ, |y| ^ α ∂gaussianReal 0 1) + L := by
  let m := ∫ y : ℝ, |y| ^ α ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg y) _
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDim' : (Fintype.card ι : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hDim
  have hP (j : ι) :
      ‖(centeredGaussianPower α (g j) : ℂ)‖ ≤ centeredGaussianPower α (g j) + 2 * m := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    change abs (|g j| ^ α - m) ≤ |g j| ^ α - m + 2 * m
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hm]
      ring)
  have hSum := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun j _ => hP j) hN'.le
  calc
    _ ≤ (∑ j, (centeredGaussianPower α (g j) + 2 * m)) / (N : ℝ) := hSum
    _ = (∑ j, centeredGaussianPower α (g j)) / (N : ℝ) +
        (Fintype.card ι : ℝ) * (2 * m) / (N : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div]
    _ ≤ L + 2 * m := by
      refine add_le_add ((le_abs_self _).trans hL) ?_
      apply (div_le_iff₀ hN').2
      simpa only [mul_comm (2 * m)] using mul_le_mul_of_nonneg_right hDim' (by positivity : 0 ≤ 2 * m)
    _ = _ := add_comm _ _

/-- A frozen Gaussian angular estimate with explicit mesh size, before specializing its scale. -/
theorem measureReal_weightedGaussianAngularAverage_grid_tail_le {ι : Type*} [Fintype ι]
    {α B H s : ℝ} (hα : α ∈ Ioo 0 2) (hB : 0 < B) (hH : 0 ≤ H) (hs : 0 ≤ s)
    {N M : ℕ} (hN : 0 < N) (hDim : Fintype.card ι ≤ N) (hLog : 2 ≤ Real.log N) (hM : 0 < M)
    (F : ι → AngularProfilePair) (hF : ∀ j, ‖F j‖ ≤ B)
    (hV : ∀ j (x y : AngularSegment), ‖(F j).1 x - (F j).1 y‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s)
    (hD : ∀ j (x y : AngularSegment), ‖(F j).2 x - (F j).2 y‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s) :
    let L := (Real.log N) ^ 4 / Real.sqrt N
    let T := 2 * (∫ y : ℝ, |y| ^ α ∂gaussianReal 0 1) + L
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).real {g |
      2 * (B * L) + (H * T) * ((M : ℝ)⁻¹) ^ s <
        ‖angularWeightedAverage N F (fun j => (centeredGaussianPower α (g j) : ℂ))‖} ≤
      (2 + 8 * ((M : ℝ) + 1)) * Real.exp (-(Real.log N)^2 / 6560) := by
  dsimp only
  let P := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let L := (Real.log N) ^ 4 / Real.sqrt N
  let m := ∫ y : ℝ, |y| ^ α ∂gaussianReal 0 1
  let T := 2 * m + L
  let b (g : ι → ℝ) (j : ι) : ℂ := centeredGaussianPower α (g j)
  let A (g : ι → ℝ) := angularWeightedAverage N F (b g)
  let v := 2 * (B * L)
  let e := Real.exp (-(Real.log N)^2 / 6560)
  let q (k : Fin (M + 1)) := angularGridPoint M k
  let BadMass : Set (ι → ℝ) := {g | L < |(∑ j, centeredGaussianPower α (g j)) / (N : ℝ)|}
  let BadV (k : Fin (M + 1)) : Set (ι → ℝ) := {g | v < ‖(A g).1 (q k)‖}
  let BadD (k : Fin (M + 1)) : Set (ι → ℝ) := {g | v < ‖(A g).2 (q k)‖}
  have hL : 0 ≤ L := by unfold L; positivity
  have hm : 0 ≤ m := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg y) _
  have hT : 0 ≤ T := by unfold T; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hMassProb : P.real BadMass ≤ 2 * e := by
    have h := measureReal_weighted_standardGaussian_log_tail_le hα (B := 1) zero_lt_one hN hDim hLog
      (fun _ : ι => 1) (by simp)
    simpa only [P, L, e, BadMass, centeredGaussianPower, one_mul] using h
  have hPoint (E : AngularProfilePair →L[ℂ] ℂ)
      (hE : ∀ j, ‖E (F j)‖ ≤ B) : P.real {g | v < ‖E (A g)‖} ≤ 4 * e := by
    have h := measureReal_complexWeighted_standardGaussian_log_tail_le hα hB hN hDim hLog
      (fun j => E (F j)) hE
    have hEq : v = 2 * (B * (Real.log N) ^ 4 / Real.sqrt N) := by unfold v L; ring
    simpa only [A, b, P, e, hEq, angularWeightedAverage_eval, centeredGaussianPower, Complex.ofReal_natCast] using h
  have hVP (k : Fin (M + 1)) : P.real (BadV k) ≤ 4 * e := by
    refine hPoint (angularProfileValueEval (q k)) (fun j => ?_)
    exact (((F j).1.norm_coe_le_norm (q k)).trans (le_max_left _ _)).trans (hF j)
  have hDP (k : Fin (M + 1)) : P.real (BadD k) ≤ 4 * e := by
    refine hPoint (angularProfileDerivativeEval (q k)) (fun j => ?_)
    exact (((F j).2.norm_coe_le_norm (q k)).trans (le_max_right _ _)).trans (hF j)
  let Bad : Set (ι → ℝ) := {g | v + (H * T) * ((M : ℝ)⁻¹) ^ s < ‖A g‖}
  have hSub : Bad ⊆ BadMass ∪ ((⋃ k, BadV k) ∪ (⋃ k, BadD k)) := by
    intro g hg
    by_contra hNot
    have hMass : |(∑ j, centeredGaussianPower α (g j)) / (N : ℝ)| ≤ L :=
      le_of_not_gt (fun h => hNot (Or.inl h))
    have hAbs : (∑ j, ‖b g j‖) / (N : ℝ) ≤ T :=
      sum_norm_centeredGaussianPower_le hN hDim α g hMass
    have hGoodV (k : Fin (M + 1)) : ‖(A g).1 (q k)‖ ≤ v :=
      le_of_not_gt fun hk => hNot (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, hk⟩)))
    have hGoodD (k : Fin (M + 1)) : ‖(A g).2 (q k)‖ ≤ v :=
      le_of_not_gt fun hk => hNot (Or.inr (Or.inr (mem_iUnion.mpr ⟨k, hk⟩)))
    have hHolder (x y : AngularSegment) (E E' : AngularProfilePair →L[ℂ] ℂ)
        (h : ∀ j, ‖E (F j) - E' (F j)‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s) :
        ‖E (A g) - E' (A g)‖ ≤ (H * T) * |(x : ℝ) - (y : ℝ)| ^ s := by
      refine (norm_angularWeightedAverage_eval_sub_le N F (b g) E E' h).trans ?_
      exact (mul_le_mul_of_nonneg_left hAbs (by positivity)).trans_eq (by ring)
    have hAll := norm_angularProfilePair_le_of_grid hM hs hv
      (mul_nonneg hH hT) (A g) hGoodV hGoodD
      (fun x y => hHolder x y (angularProfileValueEval x) (angularProfileValueEval y) (fun j => hV j x y))
      (fun x y => hHolder x y (angularProfileDerivativeEval x) (angularProfileDerivativeEval y) (fun j => hD j x y))
    exact (not_lt_of_ge hAll) hg
  have hUnion (C : Fin (M + 1) → Set (ι → ℝ)) (hC : ∀ k, P.real (C k) ≤ 4 * e) :
      P.real (⋃ k, C k) ≤ ((M : ℝ) + 1) * (4 * e) := by
    refine (measureReal_iUnion_fintype_le C).trans ?_
    calc
      _ ≤ ∑ _ : Fin (M + 1), 4 * e := Finset.sum_le_sum (fun k _ => hC k)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]
  change P.real Bad ≤ _
  calc
    _ ≤ P.real (BadMass ∪ ((⋃ k, BadV k) ∪ (⋃ k, BadD k))) := measureReal_mono hSub
    _ ≤ P.real BadMass + (P.real (⋃ k, BadV k) + P.real (⋃ k, BadD k)) :=
      (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ 2 * e + (((M : ℝ) + 1) * (4 * e) + ((M : ℝ) + 1) * (4 * e)) :=
      add_le_add hMassProb (add_le_add (hUnion BadV hVP) (hUnion BadD hDP))
    _ = _ := by unfold e; ring

end LevyProbe
