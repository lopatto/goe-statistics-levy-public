module

public import Gaussian.InterpolationInitialPoisson
public import Gaussian.FiniteVectorRankWindow

/-! The broad lower Poisson anchor of a convex rank interpolation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- One input's two-height count bound and the other input's rank envelope
provide a common interval mass after convex interpolation. The rank
envelope is needed only inside the first particle cutoff. -/
theorem im_stieltjesVector_affineInitial_ge_of_local_rank_envelope
    {n : ℕ} {x y : Fin n → ℝ} (hx : Monotone x) (i₀ : Fin n) {a η D U c B e : ℝ}
    (hη : 0 < η) (hD : 1 ≤ D) (hU : 0 ≤ U) (hc : 0 < c) (hB : 0 ≤ B)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (he : e ≤ η)
    (hCenter : |x i₀| ≤ D*η)
    (hRank : ∀ i, |x i| ≤ D*η → |y i| ≤ B*(|(i : ℝ)-(i₀ : ℝ)|/(n : ℝ)+e))
    (hXLow : c ≤ (stieltjesVector x ⟨0,η⟩).im)
    (hXUpper : (stieltjesVector x ⟨0,D*η⟩).im ≤ U) (hTail : 2*U/D ≤ c/2) :
    let R := max D (B*(2*D*U+1))
    c/(2*(R^2+1)) ≤
      (stieltjesVector (affineSpectralPosition x (fun i => y i-x i) a) ⟨0,η⟩).im := by
  classical
  intro R
  let v := affineSpectralPosition x (fun i => y i-x i) a
  let μ := finiteVectorSpectralMeasure x
  let ν := finiteVectorSpectralMeasure v
  let J := Icc (-D*η) (D*η)
  let K := Icc (-R*η) (R*η)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_finiteVectorSpectralMeasure
    (Nat.zero_lt_of_lt i₀.isLt) x
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_finiteVectorSpectralMeasure
    (Nat.zero_lt_of_lt i₀.isLt) v
  have hR : 0 ≤ R := (zero_le_one.trans hD).trans (le_max_left _ _)
  have hDη : 0 < D*η := mul_pos (zero_lt_one.trans_le hD) hη
  have hCore (i : Fin n) (hi : x i ∈ J) : v i ∈ K := by
    have hX : |x i| ≤ D*η := abs_le.mpr ⟨by simpa only [neg_mul] using hi.1,hi.2⟩
    have hRi := abs_rank_sub_div_le_of_finiteVector_centerPoisson_upper hx hDη hX hCenter hXUpper
    have hY : |y i| ≤ B*(2*D*U+1)*η := by
      refine (hRank i hX).trans ((mul_le_mul_of_nonneg_left (add_le_add hRi he) hB).trans_eq ?_)
      ring
    have hX' := hX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le : D*η ≤ R*η)
    have hY' := hY.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le : B*(2*D*U+1)*η ≤ R*η)
    have hv : v i = (1-a)*x i+a*y i := by unfold v affineSpectralPosition; ring
    have hSum : |v i| ≤ R*η := by
      rw [hv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha₁),abs_of_nonneg ha₀]
      exact (add_le_add (mul_le_mul_of_nonneg_left hX' (sub_nonneg.mpr ha₁))
        (mul_le_mul_of_nonneg_left hY' ha₀)).trans_eq (by ring)
    have h := abs_le.mp hSum
    exact ⟨by simpa only [neg_mul] using h.1,h.2⟩
  have hM : μ.real J ≤ ν.real K := by
    rw [finiteVectorSpectralMeasure_real_apply x measurableSet_Icc,
      finiteVectorSpectralMeasure_real_apply v measurableSet_Icc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hCount : finiteVectorSpectralCount x J ≤ finiteVectorSpectralCount v K := by
      unfold finiteVectorSpectralCount
      apply Finset.card_le_card
      intro i hi
      have hiJ := (@Finset.mem_filter (Fin n) (fun k => x k ∈ J) (fun k => Classical.propDecidable _)
        Finset.univ i).mp hi
      exact (@Finset.mem_filter (Fin n) (fun k => v k ∈ K) (fun k => Classical.propDecidable _)
        Finset.univ i).mpr ⟨Finset.mem_univ _,hCore i hiJ.2⟩
    exact_mod_cast hCount
  have hBall := mul_sub_im_spectralMeasureStieltjes_le_mass_of_cutoff μ (E := 0) hη hD
  rw [spectralMeasureStieltjes_finiteVector_eq_stieltjesVector,
    spectralMeasureStieltjes_finiteVector_eq_stieltjesVector] at hBall
  have hE : η*(c/2) ≤ μ.real J := by
    have hDen : (2/D)*(stieltjesVector x ⟨0,D*η⟩).im ≤ c/2 :=
      (mul_le_mul_of_nonneg_left hXUpper (by positivity)).trans ((show (2/D)*U = 2*U/D by ring).le.trans hTail)
    have hCore : c/2 ≤ (stieltjesVector x ⟨0,η⟩).im-
        (2/D)*(stieltjesVector x ⟨0,D*η⟩).im := by linarith only [hXLow,hDen]
    exact (mul_le_mul_of_nonneg_left hCore hη.le).trans
      (by simpa only [J,zero_sub,zero_add,neg_mul] using hBall)
  have hTop := measureReal_ball_mul_poissonFloor_le_im_spectralMeasureStieltjes ν
    (E := 0) hη (mul_nonneg hR hη.le)
  rw [spectralMeasureStieltjes_finiteVector_eq_stieltjesVector] at hTop
  have hEq : c/(2*(R^2+1)) = (η*(c/2))*(η/((R*η)^2+η^2)) := by
    rw [show (R*η)^2+η^2 = (R^2+1)*η^2 by ring]
    field_simp [hη.ne',show R^2+1 ≠ 0 from (by positivity : 0 < R^2+1).ne']
  rw [hEq]
  exact (mul_le_mul_of_nonneg_right (hE.trans hM) (by positivity)).trans
    (by simpa only [K,zero_sub,zero_add,neg_mul] using hTop)

/-- One input's two-height count bound and the other input's rank envelope
provide a common interval mass after convex interpolation. -/
theorem im_stieltjesVector_affineInitial_ge_of_rank_envelope
    {n : ℕ} {x y : Fin n → ℝ} (hx : Monotone x) (i₀ : Fin n) {a η D U c B e : ℝ}
    (hη : 0 < η) (hD : 1 ≤ D) (hU : 0 ≤ U) (hc : 0 < c) (hB : 0 ≤ B)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (he : e ≤ η)
    (hCenter : |x i₀| ≤ D*η)
    (hRank : ∀ i, |y i| ≤ B*(|(i : ℝ)-(i₀ : ℝ)|/(n : ℝ)+e))
    (hXLow : c ≤ (stieltjesVector x ⟨0,η⟩).im)
    (hXUpper : (stieltjesVector x ⟨0,D*η⟩).im ≤ U) (hTail : 2*U/D ≤ c/2) :
    let R := max D (B*(2*D*U+1))
    c/(2*(R^2+1)) ≤
      (stieltjesVector (affineSpectralPosition x (fun i => y i-x i) a) ⟨0,η⟩).im := by
  exact im_stieltjesVector_affineInitial_ge_of_local_rank_envelope hx i₀ hη hD hU hc hB
    ha₀ ha₁ he hCenter (fun i _ => hRank i) hXLow hXUpper hTail

end LevyProbe
