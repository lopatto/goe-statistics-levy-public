module

public import EntryLaw.ScaledTails
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-! Moment bounds for strict truncation of heavy-tailed entries. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- `l:truncated`: all nonnegative absolute moments on a bounded region are integrable. -/
theorem integrableOn_abs_rpow_cutoff {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p R : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun x : ℝ => |x| ^ p) {x | |x| < R} μ := by
  refine (integrable_const (R ^ p)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt (by fun_prop : Measurable abs)
    measurable_const : MeasurableSet {x : ℝ | |x| < R})] with x hx
  have habs : |x| ≤ R := (show |x| < R from hx).le
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
  exact Real.rpow_le_rpow (abs_nonneg x) habs hp

/-- `l:truncated`: a power-law upper tail controls the truncated moment at every
positive cutoff. Apply layer cake to the bounded variable \(\min(|x|,R)^p\). -/
theorem integral_abs_rpow_cutoff_le_of_tail {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α p R C : ℝ} (hα : 0 < α) (hp : α < p) (hR : 0 < R)
    (htail : ∀ u : ℝ, 0 < u → μ.real {x | u ≤ |x|} ≤ C / u ^ α) :
    (∫ x in {x : ℝ | |x| < R}, |x| ^ p ∂μ) ≤ C * R ^ (p - α) / (1 - α / p) := by
  let f (x : ℝ) := (min |x| R) ^ p
  let M := R ^ p
  have hp' := hα.trans hp
  have hM : 0 < M := Real.rpow_pos_of_pos hR p
  have hf_nn (x : ℝ) : 0 ≤ f x := Real.rpow_nonneg (le_min (abs_nonneg x) hR.le) p
  have hf_bound (x : ℝ) : f x ≤ M :=
    Real.rpow_le_rpow (le_min (abs_nonneg x) hR.le) (min_le_right _ _) hp'.le
  have hf : Integrable f μ :=
    (integrable_const M).mono' (by dsimp [f]; fun_prop) <| ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
      exact hf_bound x
  have hs : MeasurableSet {x : ℝ | |x| < R} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hcutoff :
      (∫ x in {x : ℝ | |x| < R}, |x| ^ p ∂μ) = ∫ x in {x : ℝ | |x| < R}, f x ∂μ := by
    refine setIntegral_congr_fun hs fun x hx => ?_
    simp only [f, min_eq_left (show |x| ≤ R from (show |x| < R from hx).le)]
  rw [hcutoff]
  refine (setIntegral_le_integral hf (ae_of_all _ hf_nn)).trans ?_
  rw [hf.integral_eq_integral_Ioc_meas_le (ae_of_all _ hf_nn) (ae_of_all _ hf_bound)]
  let g (u : ℝ) := μ.real {x | u ≤ f x}
  let h (u : ℝ) := C * u ^ (-(α / p))
  have hbound (u : ℝ) (hu : 0 < u) : g u ≤ h u := by
    let v := u ^ (1 / p)
    have hv : 0 < v := Real.rpow_pos_of_pos hu _
    have hvp : v ^ p = u := by
      dsimp only [v]
      rw [← Real.rpow_mul hu.le, one_div_mul_cancel hp'.ne', Real.rpow_one]
    have hsub : {x : ℝ | u ≤ f x} ⊆ {x | v ≤ |x|} := by
      intro x hx
      change v ≤ |x|
      apply (Real.rpow_le_rpow_iff hv.le (abs_nonneg _) hp').1
      rw [hvp]
      exact (show u ≤ f x from hx).trans
        (Real.rpow_le_rpow (le_min (abs_nonneg x) hR.le) (min_le_left _ _) hp'.le)
    have hh : C / v ^ α = h u := by
      dsimp only [v, h]
      rw [← Real.rpow_mul hu.le, show (1 / p) * α = α / p by ring,
        Real.rpow_neg hu.le, div_eq_mul_inv]
    exact ((measureReal_mono hsub).trans (htail v hv)).trans_eq hh
  have hpow : -1 < -(α / p) := by
    have hlt : α / p < 1 := (div_lt_one hp').mpr hp
    linarith
  have hInt : IntegrableOn h (Ioc 0 M) := by
    have hpInt : IntervalIntegrable (fun t : ℝ => t ^ (-(α / p))) volume 0 M :=
      intervalIntegral.intervalIntegrable_rpow' hpow
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp hpInt).const_mul C
  have hgmeas : Measurable g := by
    apply Antitone.measurable
    exact fun t u htu => measureReal_mono fun x hx => htu.trans hx
  have hgInt : IntegrableOn g (Ioc 0 M) :=
    hInt.mono' hgmeas.aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg (μ := μ))]
      exact hbound u hu.1
  change (∫ u in Ioc 0 M, g u) ≤ _
  refine (setIntegral_mono_on hgInt hInt measurableSet_Ioc (fun u hu => hbound u hu.1)).trans_eq ?_
  rw [← intervalIntegral.integral_of_le hM.le]
  dsimp only [h]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hpow)]
  have hzero : -(α / p) + 1 ≠ 0 := by linarith
  rw [Real.zero_rpow hzero, sub_zero]
  dsimp only [M]
  rw [← Real.rpow_mul hR.le, show p * (-(α / p) + 1) = p - α by field_simp; ring,
    show -(α / p) + 1 = 1 - α / p by ring]
  ring

/-- `l:truncated`: a closed lower endpoint and strict upper endpoint can be used
for the lower moment bound, with no condition on endpoint atoms. -/
theorem shell_mul_le_integral_abs_rpow_cutoff {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p a R : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) :
    a ^ p * μ.real {x | a ≤ |x| ∧ |x| < R} ≤ ∫ x in {x : ℝ | |x| < R}, |x| ^ p ∂μ := by
  let s : Set ℝ := {x | a ≤ |x| ∧ |x| < R}
  let t : Set ℝ := {x | |x| < R}
  have habs : Measurable (fun x : ℝ => |x|) := by fun_prop
  have hs : MeasurableSet s := (measurableSet_le measurable_const habs).inter
    (measurableSet_lt habs measurable_const)
  have hst : s ⊆ t := fun _ hx => hx.2
  have hint : IntegrableOn (fun x : ℝ => |x| ^ p) t μ :=
    integrableOn_abs_rpow_cutoff hp
  calc
    _ = ∫ _ in s, a ^ p ∂μ := by simp [s, mul_comm]
    _ ≤ ∫ x in s, |x| ^ p ∂μ :=
      setIntegral_mono_on (integrable_const _) (hint.mono_set hst) hs fun x hx =>
        Real.rpow_le_rpow ha hx.1 hp
    _ ≤ ∫ x in t, |x| ^ p ∂μ :=
      setIntegral_mono_set hint (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg x) p)
        (ae_of_all _ fun _ hx => hst hx)

/-- `l:truncated`: uniformly in size, the upper bound holds at any positive cutoff.
The lower bound holds once the cutoff exceeds a fixed multiple of \(N^{-1/\alpha}\). -/
theorem scaledEntryLaw_truncated_rpow_bounds {α p : ℝ} (hα : 0 < α) (hp : α < p)
    (law : EntryLaw α) :
    ∃ c C L : ℝ, 0 < c ∧ 0 < C ∧ 0 < L ∧
      ∀ (n : ℕ), 0 < n → ∀ R : ℝ, 0 < R →
        (∫ x in {x : ℝ | |x| < R}, |x| ^ p ∂(scaledEntryLaw law n)) ≤
          C / n * R ^ (p - α) ∧
        (L * (n : ℝ) ^ (-1 / α) ≤ R →
          c / n * R ^ (p - α) ≤
            ∫ x in {x : ℝ | |x| < R}, |x| ^ p ∂(scaledEntryLaw law n)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, htail⟩ := scaledEntryLaw_tail_bounds hα law
  let q := min (1 / 2) ((c₁ / (4 * c₂)) ^ (1 / α))
  have hq : 0 < q := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hq₁ : q < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hqα : 0 < q ^ α := Real.rpow_pos_of_pos hq α
  have hqC : 2 * c₂ ≤ c₁ / (2 * q ^ α) := by
    have hpow : q ^ α ≤ c₁ / (4 * c₂) := by
      calc
        q ^ α ≤ ((c₁ / (4 * c₂)) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow hq.le (min_le_right _ _) hα.le
        _ = _ := by
          have hb : 0 < c₁ / (4 * c₂) := by positivity
          rw [← Real.rpow_mul hb.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      2 * c₂ * (2 * q ^ α) = (4 * c₂) * q ^ α := by ring
      _ ≤ (4 * c₂) * (c₁ / (4 * c₂)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = c₁ := by field_simp
  have hp' := hα.trans hp
  have hden : 0 < 1 - α / p := sub_pos.mpr ((div_lt_one hp').mpr hp)
  refine ⟨q ^ p * c₂, c₂ / (1 - α / p), q⁻¹, by positivity, by positivity, inv_pos.mpr hq, ?_⟩
  intro n hn R hR
  let μ := scaledEntryLaw law n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hup (u : ℝ) (hu : 0 < u) : μ.real {x | u ≤ |x|} ≤ (c₂ / n) / u ^ α := by
    refine (htail n hn u hu.le).2.trans ?_
    rw [div_div]
    apply div_le_div_of_nonneg_left hc₂.le (mul_pos hn' (Real.rpow_pos_of_pos hu α))
    linarith
  constructor
  · refine (integral_abs_rpow_cutoff_le_of_tail hα hp hR hup).trans_eq ?_
    ring
  · intro hRscale
    have hqR : 0 < q * R := mul_pos hq hR
    have hqR_le : q * R ≤ R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq₁.le hR.le
    have hscale : 1 ≤ (n : ℝ) * (q * R) ^ α := by
      have hpre := mul_le_mul_of_nonneg_left hRscale hq.le
      rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at hpre
      calc
        1 = (n : ℝ) * ((n : ℝ) ^ (-1 / α)) ^ α := by
          rw [← Real.rpow_mul hn'.le, show (-1 / α) * α = -1 by field_simp,
            Real.rpow_neg_one, mul_inv_cancel₀ hn'.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg hn'.le _) hpre hα.le) hn'.le
    have hdenR : 0 < (n : ℝ) * R ^ α := mul_pos hn' (Real.rpow_pos_of_pos hR α)
    have htailLower : 2 * c₂ / ((n : ℝ) * R ^ α) ≤ μ.real {x | q * R ≤ |x|} := by
      calc
        2 * c₂ / ((n : ℝ) * R ^ α) ≤ (c₁ / (2 * q ^ α)) / ((n : ℝ) * R ^ α) :=
          div_le_div_of_nonneg_right hqC hdenR.le
        _ = c₁ / (2 * ((n : ℝ) * (q * R) ^ α)) := by
          rw [div_div, Real.mul_rpow hq.le hR.le]
          congr 1
          ring
        _ ≤ c₁ / ((n : ℝ) * (q * R) ^ α + 1) :=
          div_le_div_of_nonneg_left hc₁.le (by positivity) (by linarith)
        _ ≤ _ := (htail n hn (q * R) hqR.le).1
    have htailUpper : μ.real {x | R ≤ |x|} ≤ c₂ / ((n : ℝ) * R ^ α) := by
      simpa only [div_div] using hup R hR
    have hshell :
        μ.real {x | q * R ≤ |x| ∧ |x| < R} =
          μ.real {x | q * R ≤ |x|} - μ.real {x | R ≤ |x|} := by
      have hs : {x : ℝ | q * R ≤ |x| ∧ |x| < R} =
          {x | q * R ≤ |x|} \ {x | R ≤ |x|} := by
        ext x
        simp [not_le]
      rw [hs]
      exact measureReal_sdiff (fun x hx => hqR_le.trans (show R ≤ |x| from hx))
        (measurableSet_le measurable_const (by fun_prop))
    have hprob : c₂ / ((n : ℝ) * R ^ α) ≤ μ.real {x | q * R ≤ |x| ∧ |x| < R} := by
      rw [hshell]
      rw [mul_div_assoc] at htailLower
      linarith
    calc
      q ^ p * c₂ / n * R ^ (p - α) = (q * R) ^ p * (c₂ / ((n : ℝ) * R ^ α)) := by
        rw [Real.mul_rpow hq.le hR.le, Real.rpow_sub hR]
        ring
      _ ≤ (q * R) ^ p * μ.real {x | q * R ≤ |x| ∧ |x| < R} :=
        mul_le_mul_of_nonneg_left hprob (Real.rpow_nonneg hqR.le _)
      _ ≤ _ := shell_mul_le_integral_abs_rpow_cutoff hp'.le hqR.le

end LevyProbe
