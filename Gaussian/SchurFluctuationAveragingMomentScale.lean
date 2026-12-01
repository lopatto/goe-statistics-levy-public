module

public import Gaussian.SchurFluctuationAveragingWeightedPatterns
public import Gaussian.SchurFluctuationAveragingScales
public import Gaussian.SchurFluctuationAveragingEvenMoments

/-! The characteristic pole weights in the high moment expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

private theorem norm_inversePole_le_height_inv {n : ℕ} (d : Fin n → ℝ)
    {z : ℂ} (hz : 0 < z.im) (i : Fin n) : ‖inversePole d z i‖ ≤ z.im⁻¹ := by
  unfold inversePole
  rw [norm_inv]
  apply inv_anti₀ hz
  have h := Complex.abs_im_le_norm ((d i : ℂ) - z)
  rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hz] at h

/-- For `universalityperturbation2`, the characteristic pole weights absorb
every repeated index in the same microscopic scale as the singleton penalty. -/
theorem sum_singletonWeightedPoleWords_le
    {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    {z : ℂ} {η A δ : ℝ} (hη : 0 < η) (hηz : η ≤ z.im) (hNη : 1 ≤ (n : ℝ) * η)
    (hA : 1 ≤ A) (hTrace : (stieltjesVector d z).im ≤ A)
    (hδ : (Real.sqrt ((n : ℝ) * η))⁻¹ ≤ δ) :
    let w (i : Fin n) := (inversePole d z i)^2 / (n : ℂ)
    (∑ f : I → Fin n, δ ^ singletonSiteCount f * ∏ a, ‖w (f a)‖) ≤
      (Fintype.card I : ℝ) ^ Fintype.card I * (A * δ / z.im) ^ Fintype.card I := by
  intro w
  let m := Fintype.card I
  let δ₀ := (Real.sqrt ((n : ℝ) * η))⁻¹
  let a (i : Fin n) := z.im * ‖w i‖
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz : 0 < z.im := hη.trans_le hηz
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hδ₀ : 0 ≤ δ₀ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hδ₁ : δ₀ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hNη
  have hδSq : δ₀^2 = ((n : ℝ) * η)⁻¹ := by
    unfold δ₀
    rw [inv_pow,Real.sq_sqrt (by positivity)]
  have hδpos : 0 ≤ δ := hδ₀.trans hδ
  have hMass : ((n : ℝ) * z.im)⁻¹ ≤ δ₀^2 := by
    rw [hδSq]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hηz hnR.le)
  have ha (i : Fin n) : a i = (z.im / (n : ℝ)) * ‖inversePole d z i‖^2 := by
    simp only [a,w,norm_div,norm_pow,Complex.norm_natCast]
    ring
  have ha₀ (i : Fin n) : 0 ≤ a i := mul_nonneg hz.le (norm_nonneg _)
  obtain ⟨hPole₂,hPole₄⟩ := averagingInversePole_weight_bounds hn d hz hTrace
  have hSum₁ : (∑ i, a i) ≤ A := by
    simp_rw [ha,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hPole₂ (div_nonneg hz.le hnR.le)).trans_eq ?_
    field_simp [hz.ne',hnR.ne']
  have hSum₂ : (∑ i, a i ^ 2) ≤ A * δ ^ 2 := by
    simp_rw [ha,mul_pow,← pow_mul,show 2 * 2 = (4 : ℕ) by decide,← Finset.mul_sum]
    calc
      _ ≤ (z.im / (n : ℝ))^2 * (A * (n : ℝ) / z.im^3) :=
        mul_le_mul_of_nonneg_left hPole₄ (sq_nonneg _)
      _ = A * ((n : ℝ) * z.im)⁻¹ := by field_simp [hz.ne',hnR.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hMass.trans (pow_le_pow_left₀ hδ₀ hδ 2)) hA₀
  have hMax (i : Fin n) : a i ≤ δ := by
    rw [ha]
    calc
      _ ≤ (z.im / (n : ℝ)) * (z.im⁻¹)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_inversePole_le_height_inv d hz i) 2)
        (div_nonneg hz.le hnR.le)
      _ = ((n : ℝ) * z.im)⁻¹ := by field_simp [hz.ne',hnR.ne']
      _ ≤ δ₀^2 := hMass
      _ ≤ δ₀ := by simpa only [pow_two] using mul_le_of_le_one_right hδ₀ hδ₁
      _ ≤ δ := hδ
  have hWeighted := sum_singletonWeightedSiteWords_le (I := I) a ha₀ hA hδpos hSum₁ hSum₂ hMax
  have hScale :
      (∑ f : I → Fin n, δ ^ singletonSiteCount f * ∏ j, a (f j)) =
        z.im^m * (∑ f : I → Fin n, δ ^ singletonSiteCount f * ∏ j, ‖w (f j)‖) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [a,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,m]
    ring
  rw [hScale, mul_comm (z.im^m)] at hWeighted
  change _ ≤ (m : ℝ)^m * (A * δ / z.im)^m
  rw [div_pow,← mul_div_assoc]
  exact (le_div_iff₀ (pow_pos hz m)).2 hWeighted

/-- For `universalityperturbation2`, a mixed-moment estimate with one factor
`δ` for each singleton implies the sharp weighted Schur moment at order `2p`. -/
theorem integral_norm_pow_weightedGaussianSchurPoleSum_le_of_singletons
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) (s E η : ℝ) (hη : 0 < η)
    (d : Fin n → ℝ) {z : ℂ} (hηz : η ≤ z.im) (hNη : 1 ≤ (n : ℝ)*η)
    {A B δ : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hTrace : (stieltjesVector d z).im ≤ A) (hδ : (Real.sqrt ((n : ℝ)*η))⁻¹ ≤ δ)
    (p : ℕ) :
    let μ := gaussianFrom u s
    let X (i : Fin n) (y : UpperEntries n) := gaussianSchurFluctuation y s i ∅ E η
    let w (i : Fin n) := (inversePole d z i)^2 / (n : ℂ)
    (∀ f : (Fin p ⊕ Fin p) → Fin n,
      ‖∫ y, (∏ a, if schurMomentConjugate a then star (X (f a) y) else X (f a) y) ∂μ‖ ≤
        B^(2*p) * δ ^ singletonSiteCount f) →
      (∫ y, ‖∑ i, w i * X i y‖ ^ (2*p) ∂μ) ≤
        (((2*p : ℕ) : ℝ) * B * (A * δ / z.im)) ^ (2*p) := by
  intro μ X w hMom
  let I := Fin p ⊕ Fin p
  let W (f : I → Fin n) := ∏ a, if schurMomentConjugate a then star (w (f a)) else w (f a)
  let M (f : I → Fin n) := ∫ y,
    (∏ a, if schurMomentConjugate a then star (X (f a) y) else X (f a) y) ∂μ
  have hW (f : I → Fin n) : ‖W f‖ = ∏ a, ‖w (f a)‖ := by
    change ‖∏ a : I, if schurMomentConjugate a then star (w (f a)) else w (f a)‖ = _
    rw [Complex.norm_prod]
    apply Finset.prod_congr rfl
    intro a _
    split_ifs <;> simp only [norm_star]
  have hEq := congrArg Complex.re
    (ofReal_integral_norm_pow_weightedGaussianSchurSum_eq u s E η hη w p)
  simp only [Complex.ofReal_re,Complex.re_sum] at hEq
  change (∫ y, ‖∑ i, w i * X i y‖ ^ (2*p) ∂μ) = ∑ f, (W f * M f).re at hEq
  rw [hEq]
  have hCard : Fintype.card I = 2*p := by simp [I,two_mul]
  have hWeighted := sum_singletonWeightedPoleWords_le (I := I) hn d hη hηz hNη hA hTrace hδ
  change (∑ f : I → Fin n, δ ^ singletonSiteCount f * ∏ a, ‖w (f a)‖) ≤ _ at hWeighted
  rw [hCard] at hWeighted
  calc
    _ ≤ ∑ f : I → Fin n, ‖W f‖ * (B^(2*p) * δ ^ singletonSiteCount f) :=
      Finset.sum_le_sum fun f _ => (Complex.re_le_norm _).trans
        (Complex.norm_mul _ _ ▸ mul_le_mul_of_nonneg_left (hMom f) (norm_nonneg _))
    _ = B^(2*p) * ∑ f : I → Fin n, δ ^ singletonSiteCount f * ∏ a, ‖w (f a)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by rw [hW]; ring
    _ ≤ B^(2*p) * (((2*p : ℕ) : ℝ)^(2*p) * (A * δ / z.im)^(2*p)) :=
      mul_le_mul_of_nonneg_left hWeighted (pow_nonneg hB _)
    _ = _ := by simp only [mul_pow]; ring

end LevyProbe
