module

public import Local.ConcentrationProduct
public import Local.PowerRegularity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Concentration of the fractional powers of the diagonal resolvent entries. -/

@[expose] public section

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

private theorem re_neg_I_mul (z : ℂ) : (-Complex.I * z).re = z.im := by
  simp [Complex.mul_re]

/-- `expectationfnear2`: the shifted principal power of a single resolvent entry. -/
def shiftedPower (p δ : ℝ) (z : ℂ) : ℂ :=
  (-Complex.I * z + (δ : ℂ)) ^ (p : ℂ)

/-- `expectationfnear2`: the normalized diagonal sum with an optional nonnegative shift. -/
def shiftedPowerDiagonalAverage {n : ℕ} (x : UpperEntries n) (E η p δ : ℝ) : ℂ :=
  (∑ j, shiftedPower p δ (diagonalResolvent x j E η)) / (n : ℂ)

private theorem norm_shiftedPowerDiagonalAverage_sub_le {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (E η : ℝ) (hη : 0 < η) {p δ : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hδ : 0 ≤ δ) :
    ‖shiftedPowerDiagonalAverage x E η p 0 - shiftedPowerDiagonalAverage x E η p δ‖ ≤ 4*δ^p := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hNC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  let f (j : Fin n) := shiftedPower p 0 (diagonalResolvent x j E η) -
    shiftedPower p δ (diagonalResolvent x j E η)
  have hTerm (j : Fin n) : ‖f j‖ ≤ 4*δ^p := by
    let w := -Complex.I * diagonalResolvent x j E η
    have hw : 0 ≤ w.re := by
      dsimp only [w]
      rw [re_neg_I_mul]
      exact (diagonalResolvent_im_pos x j E η hη).le
    have hws : 0 ≤ (w + (δ : ℂ)).re := by
      simpa only [Complex.add_re, Complex.ofReal_re] using add_nonneg hw hδ
    simpa [f, shiftedPower, w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ,
      show ∀ z : ℂ, z - (z+(δ:ℂ)) = -(δ:ℂ) by intro z; ring]
      using norm_cpow_real_sub_le_on_right hp hp₁ hw hws
  unfold shiftedPowerDiagonalAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, hNC, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN]
  calc
    _ ≤ (∑ j, ‖f j‖) / (n : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hN.le
    _ ≤ (∑ _j : Fin n, 4*δ^p)/(n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hTerm j) hN.le
    _ = _ := by simp [nsmul_eq_mul, hN.ne']

theorem continuous_shiftedPower_diagonal {n : ℕ} (j : Fin n)
    (E η p δ : ℝ) (hη : 0 < η) (hδ : 0 ≤ δ) :
    Continuous (fun x : UpperEntries n => shiftedPower p δ (diagonalResolvent x j E η)) := by
  let z (x : UpperEntries n) := -Complex.I * diagonalResolvent x j E η + (δ : ℂ)
  have hz : Continuous z := (continuous_const.mul
    (continuous_resolventEntry j j E η hη.ne')).add continuous_const
  change Continuous (fun x => z x ^ (p : ℂ))
  apply continuous_iff_continuousAt.2
  intro x
  have hpz : 0 < (z x).re := by
    simp only [z, Complex.add_re, re_neg_I_mul, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (diagonalResolvent_im_pos x j E η hη) hδ
  have hpow : ContinuousAt (fun w : ℂ => w ^ (p : ℂ)) (z x) :=
    (Complex.hasStrictDerivAt_cpow_const
      (Complex.mem_slitPlane_iff.2 (Or.inl hpz))).hasDerivAt.continuousAt
  exact hpow.comp (hz.continuousAt (x := x))

theorem measurable_shiftedPowerDiagonalAverage {n : ℕ} (E η p δ : ℝ)
    (hη : 0 < η) (hδ : 0 ≤ δ) :
    Measurable (fun x : UpperEntries n => shiftedPowerDiagonalAverage x E η p δ) := by
  unfold shiftedPowerDiagonalAverage
  exact (Finset.measurable_fun_sum _ (fun j _ =>
    (continuous_shiftedPower_diagonal j E η p δ hη hδ).measurable)).div_const _

theorem integrable_shiftedPowerDiagonalAverage {n : ℕ}
    (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ]
    (E η : ℝ) (hη : 0 < η) {p δ : ℝ} (hp : 0 < p) (hδ : 0 ≤ δ) :
    Integrable (fun x => shiftedPowerDiagonalAverage x E η p δ) μ := by
  have hTerm (j : Fin n) :
      Integrable (fun x : UpperEntries n => shiftedPower p δ (diagonalResolvent x j E η)) μ := by
    let z (x : UpperEntries n) := -Complex.I * diagonalResolvent x j E η + (δ : ℂ)
    have hCont := continuous_shiftedPower_diagonal j E η p δ hη hδ
    refine (integrable_const ((1/η+δ)^p)).mono' hCont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    change ‖z x ^ (p : ℂ)‖ ≤ _
    rw [Complex.norm_cpow_real]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hδ]
    exact add_le_add (norm_diagonalResolvent_le_inv x j E η hη) le_rfl
  unfold shiftedPowerDiagonalAverage
  exact (integrable_finsetSum _ (fun j _ => hTerm j)).div_const _

private theorem exists_shiftedPower_component_extensions {p δ : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hδ : 0 < δ) :
    let L := Real.toNNReal (p*δ^(p-1))
    ∃ fr fi : ℂ → ℝ, LipschitzWith L fr ∧ LipschitzWith L fi ∧
      ∀ z : ℂ, 0 ≤ z.im → fr z = (shiftedPower p δ z).re ∧ fi z = (shiftedPower p δ z).im := by
  let L := Real.toNNReal (p*δ^(p-1))
  let H := {z : ℂ | 0 ≤ z.im}
  have hLip : LipschitzOnWith L (shiftedPower p δ) H := by
    apply lipschitzOnWith_iff_norm_sub_le.2
    intro z hz w hw
    change 0 ≤ z.im at hz
    change 0 ≤ w.im at hw
    have h := (lipschitzOnWith_iff_norm_sub_le.1 (lipschitzOnWith_cpow_shift_right hp hp₁ hδ))
      (x := -Complex.I * z) (y := -Complex.I * w)
      (by simpa [re_neg_I_mul] using hz) (by simpa [re_neg_I_mul] using hw)
    simpa only [shiftedPower, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul] using h
  have hr : LipschitzOnWith L (fun z => (shiftedPower p δ z).re) H := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun z hz w hw => ?_
    rw [Real.norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((lipschitzOnWith_iff_norm_sub_le.1 hLip) hz hw)
  have hi : LipschitzOnWith L (fun z => (shiftedPower p δ z).im) H := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun z hz w hw => ?_
    rw [Real.norm_eq_abs, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((lipschitzOnWith_iff_norm_sub_le.1 hLip) hz hw)
  obtain ⟨fr,hfr,her⟩ := hr.extend_real
  obtain ⟨fi,hfi,hei⟩ := hi.extend_real
  exact ⟨fr,fi,hfr,hfi,fun z hz => ⟨(her hz).symm,(hei hz).symm⟩⟩

private theorem shiftedPowerDiagonalAverage_projections {n : ℕ} (x : UpperEntries n)
    (E η : ℝ) (hη : 0 < η) (p δ : ℝ) {fr fi : ℂ → ℝ}
    (hExt : ∀ z : ℂ, 0 ≤ z.im → fr z = (shiftedPower p δ z).re ∧ fi z = (shiftedPower p δ z).im) :
    (shiftedPowerDiagonalAverage x E η p δ).re = diagonalTestAverage x E η fr ∧
      (shiftedPowerDiagonalAverage x E η p δ).im = diagonalTestAverage x E η fi := by
  have hN : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have h j := hExt (diagonalResolvent x j E η) (diagonalResolvent_im_pos x j E η hη).le
  unfold shiftedPowerDiagonalAverage diagonalTestAverage
  rw [div_eq_mul_inv, hN, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
    Complex.re_sum, Complex.im_sum, div_eq_mul_inv, (h _).1, (h _).2, and_self]

private def DiagonalLipschitzTail {n : ℕ} (μ : Measure (UpperEntries n)) (E η : ℝ) : Prop :=
  ∀ (f : ℂ → ℝ) {L : ℝ≥0}, 0 < L → LipschitzWith L f → ∀ {t : ℝ}, 0 ≤ t →
    μ.real {x | t ≤ |diagonalTestAverage x E η f - ∫ y, diagonalTestAverage y E η f ∂μ|} ≤
      2 * Real.exp (-(n : ℝ) * η^2 * t^2 / (8*(L : ℝ)^2))

/-- `expectationfnear2`: fractional diagonal concentration with an explicit real
shift; the test is centered by its expectation. -/
private theorem shiftedPowerDiagonalAverage_concentration_of_tail {n : ℕ} (hn : 0 < n)
    (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ]
    (E η : ℝ) (hη : 0 < η) (hTail : DiagonalLipschitzTail μ E η) {p δ t : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hδ : 0 < δ) (ht : 0 < t) (hSmall : 8*δ^p ≤ t/2) :
    μ.real {x | t ≤ ‖shiftedPowerDiagonalAverage x E η p 0 -
      ∫ y, shiftedPowerDiagonalAverage y E η p 0 ∂μ‖} ≤
      4 * Real.exp (-(n : ℝ)*η^2*(t/4)^2/(8*(p*δ^(p-1))^2)) := by
  let P := μ
  let R (x : UpperEntries n) := shiftedPowerDiagonalAverage x E η p 0
  let S (x : UpperEntries n) := shiftedPowerDiagonalAverage x E η p δ
  let L := Real.toNNReal (p*δ^(p-1))
  have hL : (L : ℝ) = p*δ^(p-1) := Real.coe_toNNReal _ (by positivity)
  have hLp : 0 < L := NNReal.coe_pos.mp (hL ▸ (by positivity : 0 < p*δ^(p-1)))
  have hIR : Integrable R P := integrable_shiftedPowerDiagonalAverage P E η hη hp le_rfl
  have hIS : Integrable S P := integrable_shiftedPowerDiagonalAverage P E η hη hp hδ.le
  have hbound (x : UpperEntries n) : ‖R x - S x‖ ≤ 4*δ^p :=
    norm_shiftedPowerDiagonalAverage_sub_le hn x E η hη hp hp₁ hδ.le
  have hmean : ‖(∫ y, R y ∂P) - ∫ y, S y ∂P‖ ≤ 4*δ^p := by
    rw [← integral_sub hIR hIS]
    simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all P hbound)
  have hcenter (x : UpperEntries n) :
      ‖(R x - ∫ y, R y ∂P) - (S x - ∫ y, S y ∂P)‖ ≤ t/2 := by
    have h := (norm_sub_le (R x-S x) ((∫ y, R y ∂P)-(∫ y, S y ∂P))).trans
      (add_le_add (hbound x) hmean)
    have hab : 4*δ^p + 4*δ^p ≤ t/2 := by linarith only [hSmall]
    rw [show (R x - ∫ y, R y ∂P) - (S x - ∫ y, S y ∂P) =
      (R x-S x) - ((∫ y, R y ∂P)-(∫ y, S y ∂P)) by ring]
    exact h.trans hab
  obtain ⟨fr, fi, hfr, hfi, hExt⟩ := exists_shiftedPower_component_extensions hp hp₁ hδ
  have hProj (x : UpperEntries n) :
      (S x).re = diagonalTestAverage x E η fr ∧ (S x).im = diagonalTestAverage x E η fi :=
    shiftedPowerDiagonalAverage_projections x E η hη p δ hExt
  have hRe : (∫ y, S y ∂P).re = ∫ y, diagonalTestAverage y E η fr ∂P := by
    have h := (show (∫ y, (S y).re ∂P) = (∫ y, S y ∂P).re from integral_re hIS)
    rw [← h]
    exact integral_congr_ae (ae_of_all P fun x => (hProj x).1)
  have hIm : (∫ y, S y ∂P).im = ∫ y, diagonalTestAverage y E η fi ∂P := by
    have h := (show (∫ y, (S y).im ∂P) = (∫ y, S y ∂P).im from integral_im hIS)
    rw [← h]
    exact integral_congr_ae (ae_of_all P fun x => (hProj x).2)
  let Br := {x : UpperEntries n | t/4 ≤ |diagonalTestAverage x E η fr -
    ∫ y, diagonalTestAverage y E η fr ∂P|}
  let Bi := {x : UpperEntries n | t/4 ≤ |diagonalTestAverage x E η fi -
    ∫ y, diagonalTestAverage y E η fi ∂P|}
  have hSub : {x : UpperEntries n | t ≤ ‖R x-∫ y, R y ∂P‖} ⊆ Br ∪ Bi := by
    intro x hx
    by_contra hb
    have hr : |(S x-(∫ y, S y ∂P)).re| < t/4 := by
      rw [Complex.sub_re, (hProj x).1, hRe]
      exact lt_of_not_ge (fun h => hb (Or.inl h))
    have hi : |(S x-(∫ y, S y ∂P)).im| < t/4 := by
      rw [Complex.sub_im, (hProj x).2, hIm]
      exact lt_of_not_ge (fun h => hb (Or.inr h))
    have hs : ‖S x-(∫ y, S y ∂P)‖ < t/2 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith only [hr,hi])
    have htri := norm_add_le ((R x-∫ y, R y ∂P)-(S x-∫ y, S y ∂P)) (S x-∫ y, S y ∂P)
    rw [sub_add_cancel] at htri
    have hBad : t ≤ ‖R x-(∫ y, R y ∂P)‖ := hx
    linarith only [hBad,htri,hs,hcenter x]
  have hBr := hTail fr hLp hfr (t := t/4) (by positivity)
  have hBi := hTail fi hLp hfi (t := t/4) (by positivity)
  rw [hL] at hBr hBi
  change P.real {x | t ≤ ‖R x - ∫ y, R y ∂P‖} ≤ _
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hBr hBi).trans_eq (by ring)))


/-- `expectationfnear2`: the fractional diagonal average has the manuscript's
concentration scale, with a constant depending only on the power. -/
private theorem powerDiagonalAverage_concentration_of_tail {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      ∀ μ : Measure (UpperEntries n), ∀ [IsProbabilityMeasure μ],
      ∀ E η t : ℝ, 0 < η → 0 < t → DiagonalLipschitzTail μ E η →
      μ.real {x | t ≤ ‖shiftedPowerDiagonalAverage x E η p 0 -
        ∫ y, shiftedPowerDiagonalAverage y E η p 0 ∂μ‖} ≤
        2 * Real.exp (-(n : ℝ) * (η^p*t)^(2/p)/C) := by
  let C := p^2 * (16:ℝ)^(2/p)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn μ hμ E η t hη ht hTailBound
  let δ := (t/16)^(1/p)
  have ht16 : 0 < t/16 := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos ht16 _
  have hδp : δ^p = t/16 := by
    dsimp [δ]
    rw [← Real.rpow_mul ht16.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hSmall : 8*δ^p ≤ t/2 := by rw [hδp]; linarith
  have hTail := shiftedPowerDiagonalAverage_concentration_of_tail hn μ E η hη hTailBound hp hp₁ hδ ht hSmall
  let u := (n : ℝ) * (η^p*t)^(2/p)/C
  have hP : (δ^p)^2 = (δ^(p-1))^2 * δ^2 := by
    rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_mul_natCast hδ.le,
      ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
    norm_num
    congr 1
    ring
  have hδ2 : δ^2 = t^(2/p)/(16:ℝ)^(2/p) := by
    dsimp [δ]
    rw [← Real.rpow_mul_natCast ht16.le, Real.div_rpow ht.le (by norm_num : (0:ℝ) ≤ 16)]
    norm_num
    congr 2 <;> ring
  have hη2 : (η^p)^(2/p) = η^2 := by
    rw [← Real.rpow_mul hη.le, show p*(2/p) = 2 by field_simp,
      Real.rpow_two]
  have hU : u = (n : ℝ) * η^2 * δ^2 / p^2 := by
    dsimp [u,C]
    rw [Real.mul_rpow (Real.rpow_nonneg hη.le _) ht.le, hη2, hδ2]
    ring
  have hE : -(n : ℝ)*η^2*(t/4)^2/(8*(p*δ^(p-1))^2) = -2*u := by
    have htd : t/4 = 4*δ^p := by rw [hδp]; ring
    rw [htd, mul_pow, mul_pow, hP, hU]
    have hpδ : 0 < δ^(p-1) := Real.rpow_pos_of_pos hδ _
    field_simp
    ring
  rw [hE] at hTail
  rw [show -(n : ℝ) * (η^p*t)^(2/p)/C = -u by dsimp [u]; ring]
  by_cases h : (1/2 : ℝ) ≤ Real.exp (-u)
  · exact measureReal_le_one.trans (by linarith)
  · refine hTail.trans ?_
    have he : Real.exp (-2*u) = Real.exp (-u)*Real.exp (-u) := by
      rw [← Real.exp_add, show -u+-u = -2*u by ring]
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right (lt_of_not_ge h).le (Real.exp_nonneg (-u))]


/-- `expectationfnear2`: fractional diagonal concentration with an explicit
positive shift, for independent upper entries. -/
theorem shiftedPowerDiagonalAverage_concentration {n : ℕ} (hn : 0 < n)
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (E η : ℝ) (hη : 0 < η) {p δ t : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hδ : 0 < δ) (ht : 0 < t) (hSmall : 8*δ^p ≤ t/2) :
    (Measure.pi μ).real {x | t ≤ ‖shiftedPowerDiagonalAverage x E η p 0 -
      ∫ y, shiftedPowerDiagonalAverage y E η p 0 ∂(Measure.pi μ)‖} ≤
      4 * Real.exp (-(n : ℝ)*η^2*(t/4)^2/(8*(p*δ^(p-1))^2)) :=
  shiftedPowerDiagonalAverage_concentration_of_tail hn (Measure.pi μ) E η hη
    (fun _ _ hL hf _ ht' =>
      measureReal_abs_diagonalTestAverage_sub_integral_le_of_upper_product hn μ E η hη hL hf ht')
    hp hp₁ hδ ht hSmall

/-- `expectationfnear2`: the fractional diagonal average under an upper product law. -/
theorem powerDiagonalAverage_concentration {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      ∀ μ : UpperIndex n → Measure ℝ, ∀ [∀ a, IsProbabilityMeasure (μ a)],
      ∀ E η t : ℝ, 0 < η → 0 < t →
      (Measure.pi μ).real {x | t ≤ ‖shiftedPowerDiagonalAverage x E η p 0 -
        ∫ y, shiftedPowerDiagonalAverage y E η p 0 ∂(Measure.pi μ)‖} ≤
        2 * Real.exp (-(n : ℝ) * (η^p*t)^(2/p)/C) := by
  obtain ⟨C, hC, h⟩ := powerDiagonalAverage_concentration_of_tail hp hp₁
  exact ⟨C, hC, fun n hn μ _ E η t hη ht => h n hn (Measure.pi μ) E η t hη ht
    (fun _ _ hL hf _ ht' =>
      measureReal_abs_diagonalTestAverage_sub_integral_le_of_upper_product hn μ E η hη hL hf ht')⟩

private theorem measureReal_centered_comp_eq_map {Ω X V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure Ω}
    {m : Ω → X} (hm : AEMeasurable m μ) {F : X → V} (hF : Measurable F)
    (hFs : AEStronglyMeasurable F (μ.map m)) (t : ℝ) :
    μ.real {ω | t ≤ ‖F (m ω) - ∫ y, F (m y) ∂μ‖} =
      (μ.map m).real {x | t ≤ ‖F x - ∫ y, F y ∂(μ.map m)‖} := by
  rw [← integral_map hm hFs]
  let S := {x | t ≤ ‖F x - ∫ y, F y ∂(μ.map m)‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hF.sub_const _).norm
  change μ.real (m ⁻¹' S) = (μ.map m).real S
  unfold Measure.real
  rw [Measure.map_apply_of_aemeasurable hm hS]

/-- `expectationfnear2`: the fractional diagonal average under independent
lower blocks, allowing arbitrary dependence among entries of a block. -/
theorem powerDiagonalAverage_concentration_of_independent_blocks {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) :
    ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      (B : ∀ i : Fin n, Ω → LowerEntryBlock i), iIndepFun B μ →
      (∀ i, AEMeasurable (B i) μ) → ∀ E η t : ℝ, 0 < η → 0 < t →
      let X := fun ω => upperFromLowerBlocks (fun i => B i ω)
      μ.real {ω | t ≤ ‖shiftedPowerDiagonalAverage (X ω) E η p 0 -
        ∫ y, shiftedPowerDiagonalAverage (X y) E η p 0 ∂μ‖} ≤
        2 * Real.exp (-(n : ℝ) * (η^p*t)^(2/p)/C) := by
  obtain ⟨C, hC, h⟩ := powerDiagonalAverage_concentration_of_tail hp hp₁
  refine ⟨C, hC, ?_⟩
  intro n hn Ω _ μ B hB hMeas E η t hη ht
  let X ω := upperFromLowerBlocks (fun i => B i ω)
  have hX : AEMeasurable X μ :=
    measurable_upperFromLowerBlocks.comp_aemeasurable (AEMeasurable.of_eval hMeas)
  let _ : IsProbabilityMeasure μ := hB.isProbabilityMeasure
  let _ : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hBlock : DiagonalLipschitzTail (μ.map X) E η := by
    intro f L hL hf d hd
    have hF := measurable_diagonalTestAverage (n := n) E η hη.ne' hf.continuous.measurable
    have he := measureReal_centered_comp_eq_map hX hF hF.aestronglyMeasurable d
    simp only [Real.norm_eq_abs] at he
    rw [← he]
    exact measureReal_abs_diagonalTestAverage_sub_integral_le_of_independent_blocks
      hn B hB hMeas E η hη hL hf hd
  let F (x : UpperEntries n) := shiftedPowerDiagonalAverage x E η p 0
  have hF : Measurable F := measurable_shiftedPowerDiagonalAverage E η p 0 hη le_rfl
  change μ.real {ω | t ≤ ‖F (X ω) - ∫ y, F (X y) ∂μ‖} ≤ _
  rw [measureReal_centered_comp_eq_map hX hF hF.aestronglyMeasurable t]
  exact h n hn (μ.map X) E η t hη ht hBlock

end LevyProbe
