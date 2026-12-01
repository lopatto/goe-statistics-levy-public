module

public import Gaussian.DeformedShiftDenominatorVariance
public import Gaussian.DeformedShiftDenominatorRowMoments
public import Gaussian.DeformedShiftResponseReferenceMoment

/-! Native local-law sizes reduce the denominator and response moments to
the two Ward scales used in the LSY v4 deletion estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

private theorem normalized_error_ratio_le_one {N a K : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hNa : 1 ≤ N*a) (hK : 0 ≤ K) (hKsmall : K^2 ≤ N*a) : K/(N*a) ≤ 1 := by
  apply (div_le_one (mul_pos hN ha)).2
  by_contra! h
  have hK₁ : 1 < K := hNa.trans_lt h
  nlinarith only [mul_nonneg hK (sub_nonneg.mpr hK₁.le),h,hKsmall]

private theorem nativeMinorMomentArith {N a K p : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hK : K^2 ≤ N*a) (hp : p ≤ a/N) :
    (K/(N*a))^2 ≤ 1/(N*a) ∧ (2/a)^2*p ≤ 4/(N*a) ∧
      (4*K/(N*a^2))^2 ≤ 16/(N*a^3) ∧ (5/a^2)^2*p ≤ 25/(N*a^3) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_pow]
    exact (div_le_div_of_nonneg_right hK (sq_nonneg _)).trans_eq (by field_simp [hN.ne',ha.ne'])
  · exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by
      field_simp [hN.ne',ha.ne']
      norm_num)
  · rw [div_pow,mul_pow]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num : 0 ≤ (4 : ℝ)^2))
      (sq_nonneg _)).trans_eq ?_
    field_simp [hN.ne',ha.ne']
    ring
  · exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by
      field_simp [hN.ne',ha.ne']
      norm_num)

theorem deformedShift_nativeMinor_densityBound {n : ℕ} (u : UpperEntries n) (i : Fin n) (t : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hNη : 1 ≤ (n : ℝ)*|z.im|) (hKsmall : K^2 ≤ (n : ℝ)*|z.im|)
    (hP : (gaussianFrom u t).real Gᶜ ≤ |z.im|/(n : ℝ))
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ y ∈ G, ‖normalizedMinorResolventTrace y i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    (∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂gaussianFrom u t) ≤ M+2 := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < |z.im| := abs_pos.mpr hz
  have hInv : |z.im|⁻¹*(gaussianFrom u t).real Gᶜ ≤ 1 := by
    calc
      _ ≤ |z.im|⁻¹*(|z.im|/(n : ℝ)) := mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr ha.le)
      _ = (n : ℝ)⁻¹ := by field_simp [hN.ne',ha.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ hN₁
  have hSmall := normalized_error_ratio_le_one hN ha hNη hK hKsmall
  refine (integral_abs_im_normalizedMinorResolventTrace_le_of_good u i t hz hM hK hG hFree hLocal).trans ?_
  linarith only [hSmall,hInv]

/-- With the explicit native probability and height budgets, the centered
denominator has the sum of its diagonal and off-diagonal Ward scales. -/
theorem deformedShift_native_denominatorVarianceBound_le_ward
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hNη : 1 ≤ (n : ℝ)*|z.im|) (hKsmall : K^2 ≤ (n : ℝ)*|z.im|)
    (hP : (gaussianFrom u t).real Gᶜ ≤ |z.im|/(n : ℝ))
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    let p := μ.real Gᶜ
    let C := 4*Real.exp 1*(200000 : ℝ)^2
    3*(t^2*((K/((n : ℝ)*a))^2+(2/a)^2*p)+2*t/(n : ℝ)+(∫ w, ‖Q w‖^2 ∂μ)) ≤
      3*(7+C*(M+2))*(t/(n : ℝ)+t^2/((n : ℝ)*a)) := by
  intro μ a Q p C
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := abs_pos.mpr hz
  have hK' := normalized_error_ratio_le_one hN ha hNη hK hKsmall
  obtain ⟨hKsq,hP₂,_,_⟩ := nativeMinorMomentArith hN ha hKsmall hP
  have hTiny : p ≤ a := hP.trans ((div_le_iff₀ hN).2 (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hN₁ ha.le))
  have hMom := (integral_norm_pow_gaussianSchurFluctuation_le_of_nativeMinor u hu i ht hz
    (k := 2) (by norm_num) hM hK hG hFree hLocal).2
  dsimp only at hMom
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hMom
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one,mul_one] at hMom
  have hS : ((n : ℝ)*(M+K/((n : ℝ)*a))/a)+((n : ℝ)/a^2)*p ≤ (n : ℝ)*(M+2)/a := by
    have h1 : (n : ℝ)*(M+K/((n : ℝ)*a))/a ≤ (n : ℝ)*(M+1)/a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hK') hN.le) ha.le
    have h2 : ((n : ℝ)/a^2)*p ≤ (n : ℝ)/a := (mul_le_mul_of_nonneg_left hTiny (by positivity)).trans_eq
      (by field_simp [ha.ne'])
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hQ : (∫ w, ‖Q w‖^2 ∂μ) ≤ C*(M+2)*(t^2/((n : ℝ)*a)) := by
    refine hMom.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_)
    dsimp only [C]
    field_simp [hN.ne']
    ring
  have hM' : 0 ≤ C*(M+2) := by unfold C; positivity
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hKsq hP₂) (sq_nonneg _)) le_rfl) hQ)
      (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  have hT : 0 ≤ t/(n : ℝ) := div_nonneg ht hN.le
  have hD : 0 ≤ t^2/((n : ℝ)*a) := by positivity
  change 3*(t^2*(1/((n : ℝ)*a)+4/((n : ℝ)*a))+2*t/(n : ℝ)+C*(M+2)*(t^2/((n : ℝ)*a))) ≤ _
  have he : t^2*(1/((n : ℝ)*a)+4/((n : ℝ)*a)) = 5*(t^2/((n : ℝ)*a)) := by ring
  rw [he]
  apply sub_nonneg.mp
  calc
    0 ≤ 3*((5+C*(M+2))*(t/(n : ℝ))+2*(t^2/((n : ℝ)*a))) := by
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (add_nonneg (by norm_num) hM') hT)
        (mul_nonneg (by norm_num) hD))
    _ = _ := by ring

/-- The response about the physical free derivative has the native
t²/(n|η|³) scale from the same actual local-law sizes. -/
theorem deformedShift_native_responseVarianceBound_le_ward
    {n : ℕ} (u : UpperEntries n) (i : Fin n) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hNη : 1 ≤ (n : ℝ)*|z.im|) (hKsmall : K^2 ≤ (n : ℝ)*|z.im|)
    (hP : (gaussianFrom u t).real Gᶜ ≤ |z.im|/(n : ℝ))
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ∀ v ∈ insert z (Metric.sphere z (|z.im|/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let p := μ.real Gᶜ
    (4*t^2/((n : ℝ)*a^3))*(∫ w, |(normalizedMinorResolventTrace w i z.re z.im).im| ∂μ) +
      2*t^2*((4*K/((n : ℝ)*a^2))^2+(5/a^2)^2*p)+(t*(4*K/((n : ℝ)*a^2)+(5/a^2)*p))^2 ≤
      (4*(M+2)+164)*t^2/((n : ℝ)*a^3) := by
  intro μ a p
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ha : 0 < a := abs_pos.mpr hz
  obtain ⟨_,_,hKsq,hPsq⟩ := nativeMinorMomentArith hN ha hKsmall hP
  have hDensity := deformedShift_nativeMinor_densityBound u i t hz hM hK hG hNη hKsmall hP hFree
    (fun w hw => hLocal w hw z (Set.mem_insert _ _))
  have hP₂ : (5/a^2)^2*p^2 ≤ 25/((n : ℝ)*a^3) := by
    have h := pow_le_pow_of_le_one (measureReal_nonneg : 0 ≤ p) measureReal_le_one (show 1 ≤ 2 by decide)
    rw [pow_one] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hPsq
  have hMeanBound : (t*(4*K/((n : ℝ)*a^2)+(5/a^2)*p))^2 ≤ 82*(t^2/((n : ℝ)*a^3)) := by
    rw [mul_pow]
    have h : (4*K/((n : ℝ)*a^2)+(5/a^2)*p)^2 ≤
        2*((4*K/((n : ℝ)*a^2))^2+(5/a^2)^2*p^2) := by
      rw [← mul_pow]
      nlinarith only [sq_nonneg (4*K/((n : ℝ)*a^2)-(5/a^2)*p)]
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left (add_le_add hKsq hP₂) (by norm_num))) (sq_nonneg t)).trans_eq ?_
    ring
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hDensity (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hKsq hPsq) (by positivity))) hMeanBound).trans_eq ?_
  ring

end LevyProbe
