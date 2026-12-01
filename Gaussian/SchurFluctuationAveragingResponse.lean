module

public import Gaussian.SchurFluctuationAveragingScales
public import Gaussian.DiagonalCharacteristic
public import Gaussian.SchurFluctuation
public import Gaussian.DeformedSchurError

/-! Expansion of the deformed trace in its signed Schur averages. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

private theorem poleDenominator_ne_zero {w : ℂ} (hw : 0 < w.im) (d : ℝ) :
    (d : ℂ)-w ≠ 0 := by
  intro he
  have him := congrArg Complex.im he
  exact hw.ne' (by simpa using him)

private theorem deformedDiagonal_eq_shiftedPole {n : ℕ} (u y : UpperEntries n)
    (s E η : ℝ) (hη : η ≠ 0) (m₀ : ℂ) (i : Fin n) :
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀
    let δ := traceResolvent y E η-m₀
    let v := (s : ℂ)*δ-deformedDiagonalSchurError u y s i E η
    diagonalResolvent y i E η = ((symmetricFill u i i : ℂ)-w-v)⁻¹ := by
  intro w δ v
  have h := inv_diagonalResolvent_eq_fullTrace_add_deformedError u y s i E η hη
  rw [← inv_inv (diagonalResolvent y i E η),h]
  congr 1
  unfold w v δ
  ring

/-- For `universalityperturbation2`, averaging the exact inverse expansion
keeps the signed linear Schur sum and an explicit quadratic remainder. -/
theorem deformedTrace_secondOrderResponse_eq {n : ℕ} (u y : UpperEntries n)
    {s E η : ℝ} (hη : 0 < η) (m₀ : ℂ)
    (hw : 0 < ((E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀).im)
    (hFix : stieltjesVector (fun i => symmetricFill u i i)
      ((E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀) = m₀) :
    let d := fun i => symmetricFill u i i
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀
    let δ := traceResolvent y E η-m₀
    let e := fun i => deformedDiagonalSchurError u y s i E η
    let v := fun i => (s : ℂ)*δ-e i
    let p := inversePole d w
    characteristicSlope d s w*δ =
      -(∑ i, (p i)^2/(n : ℂ)*e i) +
        (∑ i, (v i)^2*diagonalResolvent y i E η*(p i)^2)/(n : ℂ) := by
  intro d w δ e v p
  let f (i : Fin n) := diagonalResolvent y i E η
  let b (i : Fin n) := (d i : ℂ)-w
  have hf (i : Fin n) : f i = (b i-v i)⁻¹ :=
    deformedDiagonal_eq_shiftedPole u y s E η hη.ne' m₀ i
  have hb (i : Fin n) : b i ≠ 0 := poleDenominator_ne_zero hw (d i)
  have ha (i : Fin n) : b i-v i ≠ 0 := by
    intro h
    have hPos := diagonalResolvent_im_pos y i E η hη
    change 0 < (f i).im at hPos
    simp [hf i,h] at hPos
  have hExpand (i : Fin n) :
      f i = p i + v i*(p i)^2 + (v i)^2*f i*(p i)^2 := by
    have hPole : p i = (b i)⁻¹ := rfl
    rw [hPole,hf i]
    field_simp [hb i,ha i]
    ring
  have hAvg : traceResolvent y E η =
      m₀ + ((s : ℂ)*δ)*((∑ i, (p i)^2)/(n : ℂ)) -
        (∑ i, (p i)^2/(n : ℂ)*e i) +
        (∑ i, (v i)^2*f i*(p i)^2)/(n : ℂ) := by
    have hMean : (∑ i, p i)/(n : ℂ) = m₀ := by
      rw [← hFix]
      unfold stieltjesVector p inversePole
      rw [Fintype.card_fin]
      ring
    change (∑ i, f i)/(n : ℂ) = _
    have hExpanded : (∑ i, f i) = ∑ i, (p i + v i*(p i)^2 + (v i)^2*f i*(p i)^2) :=
      Finset.sum_congr rfl fun i _ => hExpand i
    rw [hExpanded]
    simp only [Finset.sum_add_distrib]
    have hLin :
        (∑ i, v i*(p i)^2)/(n : ℂ) =
          ((s : ℂ)*δ)*((∑ i, (p i)^2)/(n : ℂ)) - (∑ i, (p i)^2/(n : ℂ)*e i) := by
      have hE (i : Fin n) : (p i)^2/(n : ℂ)*e i = e i*(p i)^2/(n : ℂ) := by ring
      simp_rw [hE]
      rw [← Finset.sum_div]
      unfold v
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
      ring
    rw [add_div,add_div,hMean,hLin]
    ring
  change characteristicSlope d s w*δ =
    -(∑ i, (p i)^2/(n : ℂ)*e i)+(∑ i, (v i)^2*f i*(p i)^2)/(n : ℂ)
  have hSlope : characteristicSlope d s w =
      1-(s : ℂ)*((∑ i, (p i)^2)/(n : ℂ)) := by
    unfold characteristicSlope p
    rw [Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  rw [hSlope]
  unfold δ at hAvg ⊢
  linear_combination hAvg

/-- The centered Schur form enters the diagonal denominator with a minus sign.
The other terms are the diagonal Gaussian increment and the trace deletion. -/
theorem deformedDiagonalSchurError_eq_fluctuation {n : ℕ} (u y : UpperEntries n)
    (s : ℝ) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    deformedDiagonalSchurError u y s i E η =
      ((symmetricFill y i i-symmetricFill u i i : ℝ) : ℂ) -
        gaussianSchurFluctuation y s i ∅ E η +
        (s : ℂ)*(traceResolvent y E η-normalizedMinorResolventTrace y i E η) := by
  unfold deformedDiagonalSchurError gaussianSchurFluctuation
  rw [excludedSchurCoefficient_empty y i E η hη]
  unfold normalizedMinorResolventTrace
  push_cast
  ring

/-- On the weak-law neighborhood, the quadratic response remainder is bounded
by the square of the Schur shift measured relative to the characteristic height. -/
theorem norm_deformedTraceSecondOrderRemainder_le {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) {s E η : ℝ} (hη : 0 < η) (m₀ : ℂ)
    (hw : 0 < ((E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀).im)
    {A B : ℝ}
    (hTrace : (stieltjesVector (fun i => symmetricFill u i i)
      ((E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀)).im ≤ A) :
    let d := fun i => symmetricFill u i i
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀
    let δ := traceResolvent y E η-m₀
    let e := fun i => deformedDiagonalSchurError u y s i E η
    let v := fun i => (s : ℂ)*δ-e i
    let p := inversePole d w
    (∀ i, ‖v i‖ ≤ w.im/2) →
    (∀ i, ‖v i‖ ≤ B) →
    ‖(∑ i, (v i)^2*diagonalResolvent y i E η*(p i)^2)/(n : ℂ)‖ ≤
      2*A*(B/w.im)^2 := by
  intro d w δ e v p hClose hBound
  let f (i : Fin n) := diagonalResolvent y i E η
  let b (i : Fin n) := (d i : ℂ)-w
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hW : 0 < w.im := hw
  have hBase (i : Fin n) : w.im ≤ ‖b i‖ := by
    have h := Complex.abs_im_le_norm (b i)
    unfold b at h
    rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,abs_of_pos hW] at h
  have hf (i : Fin n) : f i = (b i-v i)⁻¹ :=
    deformedDiagonal_eq_shiftedPole u y s E η hη.ne' m₀ i
  have hp (i : Fin n) : p i = (b i)⁻¹ := rfl
  have hPole (i : Fin n) : ‖p i‖ ≤ w.im⁻¹ := by
    rw [hp i,norm_inv]
    exact inv_anti₀ hW (hBase i)
  have hDiag (i : Fin n) : ‖f i‖ ≤ 2*‖p i‖ := by
    have hb : 0 < ‖b i‖ := hW.trans_le (hBase i)
    have hNear : ‖b i‖/2 ≤ ‖b i-v i‖ := by
      have h := norm_sub_norm_le (b i) (b i-v i)
      rw [show b i-(b i-v i) = v i by ring] at h
      linarith only [h,hClose i,hBase i]
    rw [hf i,hp i,norm_inv,norm_inv]
    exact (inv_anti₀ (half_pos hb) hNear).trans_eq (by rw [inv_div,div_eq_mul_inv])
  have hTerm (i : Fin n) :
      ‖(v i)^2*f i*(p i)^2‖ ≤ (2*B^2*w.im⁻¹)*‖p i‖^2 := by
    rw [norm_mul,norm_mul,norm_pow,norm_pow]
    have hv := pow_le_pow_left₀ (norm_nonneg _) (hBound i) 2
    calc
      _ ≤ (B^2*(2*‖p i‖))*‖p i‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hv (hDiag i) (by positivity) (by positivity))
          (sq_nonneg _)
      _ = (2*B^2*‖p i‖)*‖p i‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPole i) (by positivity))
        (sq_nonneg _)
  have hMass : (∑ i, ‖p i‖^2) ≤ A*(n : ℝ)/w.im :=
    (averagingInversePole_weight_bounds hn d hW hTrace).1
  change ‖(∑ i, (v i)^2*f i*(p i)^2)/(n : ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_natCast]
  calc
    _ ≤ (∑ i, ‖(v i)^2*f i*(p i)^2‖)/(n : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hN.le
    _ ≤ (∑ i, (2*B^2*w.im⁻¹)*‖p i‖^2)/(n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hTerm i) hN.le
    _ ≤ ((2*B^2*w.im⁻¹)*(A*(n : ℝ)/w.im))/(n : ℝ) := by
      rw [← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by positivity)) hN.le
    _ = _ := by field_simp [hN.ne',hW.ne']

/-- A positive characteristic slope converts the signed Schur average and
its quadratic remainder into a bound on the full trace error. -/
theorem norm_deformedTrace_sub_le_signedSchurAverage {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) {s E η : ℝ} (hη : 0 < η) (m₀ : ℂ)
    (hw : 0 < ((E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀).im)
    (hFix : stieltjesVector (fun i => symmetricFill u i i)
      ((E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀) = m₀)
    {A B b : ℝ} (hb : 0 < b) (hA : m₀.im ≤ A) :
    let d := fun i => symmetricFill u i i
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(s : ℂ)*m₀
    let δ := traceResolvent y E η-m₀
    let e := fun i => deformedDiagonalSchurError u y s i E η
    let v := fun i => (s : ℂ)*δ-e i
    let p := inversePole d w
    b ≤ (characteristicSlope d s w).re →
    (∀ i, ‖v i‖ ≤ w.im/2) →
    (∀ i, ‖v i‖ ≤ B) →
    ‖δ‖ ≤ (‖∑ i, (p i)^2/(n : ℂ)*e i‖ + 2*A*(B/w.im)^2)/b := by
  intro d w δ e v p hSlope hClose hBound
  have hEq := deformedTrace_secondOrderResponse_eq u y hη m₀ hw hFix
  have hRem := norm_deformedTraceSecondOrderRemainder_le hn u y hη m₀ hw
    (hFix.symm ▸ hA) hClose hBound
  change characteristicSlope d s w*δ =
    -(∑ i, (p i)^2/(n : ℂ)*e i) + (∑ i, (v i)^2*diagonalResolvent y i E η*(p i)^2)/(n : ℂ) at hEq
  apply (le_div_iff₀ hb).2
  rw [mul_comm]
  calc
    _ ≤ ‖characteristicSlope d s w*δ‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hSlope.trans (Complex.re_le_norm _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_neg _)) hRem)

/-- For `universalityperturbation2`, on a weak diagonal-law event of size ξ
the signed Schur average controls the physical trace with a quadratic ξ² error. -/
theorem norm_deformedTrace_sub_freeStieltjes_le_signedSchurAverage {n : ℕ} (hn : 0 < n)
    (u y : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    {A c b L ξ : ℝ} (hc : 0 < c) (hb : 0 < b) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) :
    let d := fun i => symmetricFill u i i
    let w := subordinatePoint u s E η
    let m₀ := freeStieltjes u s E η
    let δ := traceResolvent y E η-m₀
    let e := fun i => deformedDiagonalSchurError u y s i E η
    c ≤ m₀.im → m₀.im ≤ A →
    b ≤ (characteristicSlope d s w).re →
    ‖δ‖ ≤ L*ξ → (∀ i, ‖e i‖ ≤ w.im*ξ) → (L/c+1)*ξ ≤ 1/2 →
    ‖δ‖ ≤ (‖∑ i, (inversePole d w i)^2/(n : ℂ)*e i‖ + 2*A*((L/c+1)*ξ)^2)/b := by
  intro d w m₀ δ e hLow hUp hSlope hNear hError hSmall
  obtain ⟨hw,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs hη
  let B := w.im*((L/c+1)*ξ)
  have hTime : s ≤ w.im/c := by
    apply (le_div_iff₀ hc).2
    change s*c ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    have h := mul_le_mul_of_nonneg_left hLow hs
    change s*c ≤ s*(freeStieltjes u s E η).im at h
    linarith only [h,hη]
  have hBound (i : Fin n) : ‖(s : ℂ)*δ-e i‖ ≤ B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_of_nonneg hs]
    calc
      _ ≤ s*(L*ξ) + w.im*ξ := add_le_add (mul_le_mul_of_nonneg_left hNear hs) (hError i)
      _ ≤ (w.im/c)*(L*ξ) + w.im*ξ :=
        add_le_add (mul_le_mul_of_nonneg_right hTime (mul_nonneg hL hξ)) le_rfl
      _ = B := by unfold B; ring
  have hClose (i : Fin n) : ‖(s : ℂ)*δ-e i‖ ≤ w.im/2 := by
    refine (hBound i).trans ?_
    unfold B
    exact (mul_le_mul_of_nonneg_left hSmall hw.le).trans_eq (by ring)
  have hScale : B/w.im = (L/c+1)*ξ := mul_div_cancel_left₀ _ hw.ne'
  have hResponse := norm_deformedTrace_sub_le_signedSchurAverage hn u y hη m₀ hw hFix
    hb hUp hSlope hClose hBound
  change ‖δ‖ ≤ (‖∑ i, (inversePole d w i)^2/(n : ℂ)*e i‖ + 2*A*(B/w.im)^2)/b at hResponse
  simpa only [hScale] using hResponse

private theorem measureReal_norm_gt_le_sqMoment_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℂ} (hf : MemLp f 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {y | t < ‖f y‖} ≤ (∫ y, ‖f y‖^2 ∂μ)/t^2 := by
  have hSub : {y | t < ‖f y‖} ⊆ {y | t^2 ≤ ‖f y‖^2} :=
    fun _ hy => pow_le_pow_left₀ ht.le (le_of_lt hy) _
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (sq_nonneg t)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      hf.norm.integrable_sq _)

/-- For `universalityperturbation2`, a second-moment estimate of the signed Schur
average controls the probability that the physical trace leaves the sharp scale.
The probability of the weak-law complement is recorded separately. -/
theorem measureReal_deformedTrace_sub_freeStieltjes_gt_le_signedSchurAverage {n : ℕ}
    (hn : 0 < n) (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ] {bad : Set (UpperEntries n)}
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    {A c b L ξ t : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hL : 0 ≤ L) (hξ : 0 ≤ ξ) (ht : 0 < t) (hSmall : (L/c+1)*ξ ≤ 1/2) :
    let d := fun i => symmetricFill u i i
    let w := subordinatePoint u s E η
    let m₀ := freeStieltjes u s E η
    let avg := fun y => ∑ i, (inversePole d w i)^2/(n : ℂ)*deformedDiagonalSchurError u y s i E η
    c ≤ m₀.im → m₀.im ≤ A →
    b ≤ (characteristicSlope d s w).re →
    (∀ y ∉ bad, ‖traceResolvent y E η-m₀‖ ≤ L*ξ) →
    (∀ y ∉ bad, ∀ i, ‖deformedDiagonalSchurError u y s i E η‖ ≤ w.im*ξ) →
    MemLp avg 2 μ →
    μ.real {y | (t+2*A*((L/c+1)*ξ)^2)/b < ‖traceResolvent y E η-m₀‖} ≤
      μ.real bad + (∫ y, ‖avg y‖^2 ∂μ)/t^2 := by
  intro d w m₀ avg hLow hUp hSlope hNear hErr hAvg
  have hSub :
      {y | (t+2*A*((L/c+1)*ξ)^2)/b < ‖traceResolvent y E η-m₀‖} ⊆
        bad ∪ {y | t < ‖avg y‖} := by
    intro y hy
    by_cases hBad : y ∈ bad
    · exact Or.inl hBad
    · right
      change t < ‖avg y‖
      apply lt_of_not_ge
      intro hSmallAvg
      have hTrace := norm_deformedTrace_sub_freeStieltjes_le_signedSchurAverage hn u y hDiag
        hs hη hc hb hL hξ hLow hUp hSlope (hNear y hBad) (hErr y hBad) hSmall
      have hAbs : ‖traceResolvent y E η-m₀‖ ≤ (t+2*A*((L/c+1)*ξ)^2)/b :=
        hTrace.trans (div_le_div_of_nonneg_right (add_le_add hSmallAvg le_rfl) hb.le)
      exact (not_lt_of_ge hAbs) hy
  exact ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl (measureReal_norm_gt_le_sqMoment_div hAvg ht))

end LevyProbe
