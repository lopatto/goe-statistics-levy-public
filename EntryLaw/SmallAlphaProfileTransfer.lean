module

public import EntryLaw.SmallAlphaGammaEvent
public import EntryLaw.SmallAlphaMomentScales

/-! Converting Gaussian concentration into error bounds for expectations. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- Joint strong measurability of the normalized Gaussian powers times the
weighted coefficient profiles. -/
theorem stronglyMeasurable_normalizedGaussianAngularProfilePair {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {α r : ℝ} (hα : 0 < α) (hβ₁ : α/2 < 1) (hr : 0 < r) (hs : 0 < r+α/2-1)
    (n : ℕ) {A : Ω → ι → AngularHalfPlane} {g : Ω → ι → ℝ}
    (hA : Measurable A) (hg : Measurable g) :
    StronglyMeasurable (fun x => normalizedGaussianAngularProfilePair hα hβ₁ hr hs n (A x) (g x)) := by
  let C (x : Ω) (j : ι) := angularWeightedProfilePair (half_pos hα) hβ₁ hr hs (A x j)
  let w (x : Ω) (j : ι) := (normalizedGaussianPowerWeight α (g x j) : ℂ)
  have hC (j : ι) : StronglyMeasurable (fun x => C x j) :=
    (continuous_angularWeightedProfilePair (half_pos hα) hβ₁ hr hs).stronglyMeasurable.comp_measurable
      ((measurable_pi_apply j).comp hA)
  have hw (j : ι) : StronglyMeasurable (fun x => w x j) := by
    have hEval : Measurable (fun x : Ω => g x j) := (measurable_pi_apply j).comp hg
    refine (Complex.continuous_ofReal.measurable.comp ?_).stronglyMeasurable
    exact (((measurable_rpow_const α).comp (continuous_abs.measurable.comp hEval)).div_const _)
  change StronglyMeasurable (fun x => ((Real.Gamma (1-α/2)/(n:ℝ) : ℝ) : ℂ) • ∑ j : ι, w x j • C x j)
  have hSum : StronglyMeasurable (fun x => ∑ j : ι, w x j • C x j) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun j _ => (hw j).smul (hC j))
  exact hSum.const_smul ((Real.Gamma (1-α/2)/(n:ℝ) : ℝ) : ℂ)

theorem stronglyMeasurable_gaussianAngularMinorProfile {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    StronglyMeasurable (fun gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n =>
      gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1) := by
  unfold gaussianAngularMinorProfile
  apply stronglyMeasurable_normalizedGaussianAngularProfilePair _ _ _ _ n _ measurable_fst
  exact Measurable.of_eval fun j => (measurable_rotatedDiagonalResolvent j.val E η hη).comp
    ((measurable_zeroSites {i}).comp measurable_snd)

/-- A bounded Bochner integral with a small pointwise error off an exceptional set. -/
theorem norm_integral_sub_const_le_of_small_exception {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → V} (hF : Integrable F μ)
    {D : Set Ω} (hD : MeasurableSet D) (hSmall : μ.real D < 1)
    (v : V) {e B : ℝ} (he : 0 ≤ e)
    (hGood : ∀ x ∉ D, ‖F x-v‖ ≤ e) (hCap : ∀ x, ‖F x‖ ≤ B) :
    ‖(∫ x, F x ∂μ)-v‖ ≤ 2*e+2*B*μ.real D := by
  have hNonempty : ∃ x : Ω, x ∉ D := by
    by_contra! hh
    have hEq : D = univ := Set.eq_univ_of_forall hh
    rw [hEq,probReal_univ] at hSmall
    exact (lt_irrefl _ hSmall)
  obtain ⟨x,hx⟩ := hNonempty
  have hv : ‖v‖ ≤ B+e := by
    calc
      _ = ‖F x-(F x-v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖F x‖+‖F x-v‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hCap x) (hGood x hx)
  let U := D.indicator (fun _ : Ω => 2*B+e)
  have hU : Integrable U μ := (integrable_const _).indicator hD
  have hLe (x : Ω) : ‖F x-v‖ ≤ e+U x := by
    by_cases hx : x ∈ D
    · have h := (norm_sub_le (F x) v).trans (add_le_add (hCap x) hv)
      rw [show U x = 2*B+e from indicator_of_mem hx _]
      linarith
    · rw [show U x = 0 from indicator_of_notMem hx _,add_zero]
      exact hGood x hx
  have hC : Integrable (fun _ : Ω => v) μ := integrable_const _
  have hI : Integrable (fun x => F x-v) μ := hF.sub hC
  calc
    _ = ‖∫ x, F x-v ∂μ‖ := by rw [integral_sub hF hC,integral_const,probReal_univ,one_smul]
    _ ≤ ∫ x, ‖F x-v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, e+U x ∂μ := integral_mono hI.norm ((integrable_const _).add hU) hLe
    _ = e+(2*B+e)*μ.real D := by
      rw [integral_add (integrable_const _) hU,integral_const,probReal_univ,one_smul]
      simp only [U,integral_indicator_const _ hD,smul_eq_mul]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hSmall.le he
      linarith

/-- A log-squared exponential is eventually smaller than any prescribed
inverse power of the matrix size. -/
theorem eventually_logSquare_exp_le_nat_rpow {C : ℝ} (hC : 0 < C) (k : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(Real.log n)^2/C) ≤ (n : ℝ)^(-k) := by
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (C*k),eventually_ge_atTop (1 : ℕ)] with n hL hn
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hL₀ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).2 (by simpa only [mul_comm] using hL)) hL₀
  rw [Real.rpow_def_of_pos hN]
  apply Real.exp_le_exp.mpr
  calc
    _ = -(Real.log n/C*Real.log n) := by ring
    _ ≤ -(k*Real.log n) := neg_le_neg h
    _ = _ := by ring

/-- In a bounded-height rectangle, the angular rate is at least a fixed
multiple of `N^(-s/2)`. -/
theorem smallAlphaAngularScale_ge {α s η η₀ : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hHt : η ≤ η₀) {n : ℕ} (hn : 0 < n) :
    η₀^(-α/2)*(n : ℝ)^(-s/2) ≤ 1/((n : ℝ)^(s/2)*η^(α/2)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR := Real.rpow_le_rpow_of_nonpos hη hHt (show -α/2 ≤ 0 by linarith)
  calc
    _ ≤ η^(-α/2)*(n : ℝ)^(-s/2) :=
      mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hn'.le _)
    _ = _ := by
      rw [show -α/2 = -(α/2) by ring,show -s/2 = -(s/2) by ring,
        Real.rpow_neg hη.le,Real.rpow_neg hn'.le,one_div,mul_inv,mul_comm]

/-- The tail of the Gaussian concentration event is negligible even after a
polynomial height cap. Only the same angular rate remains after integration. -/
theorem eventually_norm_integral_sub_const_le_angularScale {α s ε C L B k : ℝ}
    (hα : 0 < α) (hs : s ∈ Ioo 0 (α/2)) (hε : 0 < ε)
    (hC : 0 < C) (hL : 0 ≤ L) (hB : 0 ≤ B) (hk : 0 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η → η ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      ∀ {Ω V : Type} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
        [CompleteSpace V] (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → V},
      Integrable F μ → ∀ {D : Set Ω}, MeasurableSet D →
      μ.real D ≤ C*Real.exp (-(Real.log n)^2/C) →
      ∀ v : V, (∀ x ∉ D, ‖F x-v‖ ≤ L*(C*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2)))) →
      (∀ x, ‖F x‖ ≤ B*η^(-k)) →
      ‖(∫ x, F x ∂μ)-v‖ ≤ K*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2)) := by
  let d := (ε⁻¹)^(-α/2)
  have hd : 0 < d := Real.rpow_pos_of_pos (inv_pos.mpr hε) _
  let K := 1+2*L*C+2*B*(C/d)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_logSquare_exp_le_nat_rpow hC (k/2+s/2),
    eventually_logSquare_exp_le_nat_rpow hC 1, hLog.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop C, eventually_ge_atTop (1 : ℕ)]
    with n hTail hTail₁ hL₁ hnC hn
  intro η hη hHt hHeight Ω V _ _ _ _ μ _ F hF D hD hP v hG hCap
  have hn₀ : 0 < n := Nat.succ_le_iff.mp hn
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hLogs : 1 ≤ (Real.log n)^s := Real.one_le_rpow hL₁ hs.1.le
  let R := 1/((n : ℝ)^(s/2)*η^(α/2))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hScale : d*(n : ℝ)^(-s/2) ≤ R := smallAlphaAngularScale_ge hα hη hHt hn₀
  have hη₀ := inverse_sqrt_le_of_smallAlpha_height hα hs.2 hε hn₀ hHeight
  have hEta : η^(-k) ≤ (n : ℝ)^(k/2) := by
    calc
      _ ≤ ((n : ℝ)^(-(1/2 : ℝ)))^(-k) := Real.rpow_le_rpow_of_nonpos
        (Real.rpow_pos_of_pos hN _) hη₀ (neg_nonpos.mpr hk)
      _ = _ := by rw [← Real.rpow_mul hN.le]; congr 1; ring
  have hSmall : μ.real D < 1 := by
    calc
      _ ≤ C*Real.exp (-(Real.log n)^2/C) := hP
      _ ≤ C*(n : ℝ)^(-(1 : ℝ)) := mul_le_mul_of_nonneg_left hTail₁ hC.le
      _ < 1 := by rw [Real.rpow_neg_one,← div_eq_mul_inv]; exact (div_lt_one hN).2 hnC
  have hAbs : η^(-k)*μ.real D ≤ (C/d)*R := by
    calc
      _ ≤ (n : ℝ)^(k/2)*(C*(n : ℝ)^(-(k/2+s/2))) :=
        mul_le_mul hEta (hP.trans (mul_le_mul_of_nonneg_left hTail hC.le)) (measureReal_nonneg) (by positivity)
      _ = C*((n : ℝ)^(k/2)*(n : ℝ)^(-(k/2+s/2))) := by ring
      _ = C*(n : ℝ)^(-s/2) := by
        rw [← Real.rpow_add hN,show k/2+(-(k/2+s/2)) = -s/2 by ring]
      _ = (C/d)*(d*(n : ℝ)^(-s/2)) := by field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)
  have hE : 0 ≤ L*(C*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2))) := by positivity
  have hDiff := norm_integral_sub_const_le_of_small_exception μ hF hD hSmall v hE hG hCap
  calc
    _ ≤ 2*(L*(C*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2))))+2*(B*η^(-k))*μ.real D := hDiff
    _ = 2*L*C*(Real.log n)^s*R+2*B*(η^(-k)*μ.real D) := by dsimp only [R]; ring
    _ ≤ 2*L*C*(Real.log n)^s*R+2*B*((C/d)*R) := by gcongr
    _ ≤ 2*L*C*(Real.log n)^s*R+2*B*((C/d)*((Real.log n)^s*R)) := by
      gcongr
      exact le_mul_of_one_le_left hR hLogs
    _ ≤ _ := by
      have hX : 0 ≤ (Real.log n)^s*R := mul_nonneg (zero_le_one.trans hLogs) hR
      have hK' : 2*L*C+2*B*(C/d) ≤ K := by dsimp only [K]; linarith
      change _ ≤ K*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2))
      calc
        _ = (2*L*C+2*B*(C/d))*((Real.log n)^s*R) := by ring
        _ ≤ K*((Real.log n)^s*R) := mul_le_mul_of_nonneg_right hK' hX
        _ = _ := by dsimp only [R]; ring

end LevyProbe
