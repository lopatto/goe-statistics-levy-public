module

public import EntryLaw.GaussianTime
public import Mathlib.Probability.ConditionalProbability

/-! The one-entry conditional moments used by the comparison. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- `chipsi`: the strict cutoff event at a prescribed radius. -/
def belowCutoff (R : ℝ) : Set ℝ := {x | |x| < R}

@[simp]
theorem mem_belowCutoff {x R : ℝ} : x ∈ belowCutoff R ↔ |x| < R := Iff.rfl

/-- `chipsi`: the strict cutoff event is measurable. -/
theorem measurableSet_belowCutoff (R : ℝ) : MeasurableSet (belowCutoff R) :=
  measurableSet_lt (by fun_prop) measurable_const

/-- `chipsi`: the gate retaining the small part of a fixed entry. -/
def smallPart (R x : ℝ) : ℝ := if |x| < R then x else 0

/-- `chipsi`: on the label-zero region, this gate retains just the middle entries. -/
def middlePart (R x : ℝ) : ℝ := if R ≤ |x| then x else 0

/-- `chipsi`: normalize a set integral by the conditioning probability. -/
theorem integral_cond_real_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) (f : Ω → ℝ) :
    (∫ x, f x ∂(cond μ s)) = (∫ x in s, f x ∂μ) / μ.real s := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, Measure.real, div_eq_mul_inv,
    mul_comm]

/-- `l:truncatedc`: conditioning below a cutoff of probability at least one half
costs at most a factor two in the truncated absolute moment. -/
theorem integral_cond_below_abs_rpow_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {R r : ℝ}
    (h : 1 / 2 ≤ μ.real (belowCutoff R)) :
    (∫ x, |x| ^ r ∂(cond μ (belowCutoff R))) ≤
      2 * ∫ x in belowCutoff R, |x| ^ r ∂μ := by
  rw [integral_cond_real_eq_div, div_le_iff₀ (by linarith : 0 < μ.real (belowCutoff R))]
  have hnonneg : 0 ≤ ∫ x in belowCutoff R, |x| ^ r ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) r
  have hscale : 1 ≤ 2 * μ.real (belowCutoff R) := by linarith
  calc
    _ = (∫ x in belowCutoff R, |x| ^ r ∂μ) * 1 := (mul_one _).symm
    _ ≤ (∫ x in belowCutoff R, |x| ^ r ∂μ) * (2 * μ.real (belowCutoff R)) :=
      mul_le_mul_of_nonneg_left hscale hnonneg
    _ = _ := by ring

/-- `l:truncatedc`: discarding the smallest entries cannot increase an absolute
moment on the label-zero region. -/
theorem integral_cond_middlePart_abs_rpow_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s R r : ℝ} (hr : 0 < r) :
    (∫ x, |middlePart s x| ^ r ∂(cond μ (belowCutoff R))) ≤
      ∫ x, |x| ^ r ∂(cond μ (belowCutoff R)) := by
  rw [integral_cond_real_eq_div, integral_cond_real_eq_div]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  have hmeas : Measurable (middlePart s) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  have hpoint (x : ℝ) : |middlePart s x| ^ r ≤ |x| ^ r := by
    unfold middlePart
    split
    · exact le_rfl
    · rw [abs_zero, Real.zero_rpow hr.ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hfull : IntegrableOn (fun x : ℝ => |x| ^ r) (belowCutoff R) μ :=
    integrableOn_abs_rpow_cutoff hr.le
  have hmiddle : IntegrableOn (fun x : ℝ => |middlePart s x| ^ r) (belowCutoff R) μ := by
    refine hfull.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hpoint x
  exact setIntegral_mono_on hmiddle hfull (measurableSet_belowCutoff R) (fun x _ => hpoint x)

/-- `l:truncatedc`, `papb`: the small law (whose draw is gated by the Bernoulli
labels) and the middle part conditional on a zero large-entry label. -/
theorem scaledEntryLaw_conditional_abs_rpow_bounds {α r : ℝ}
    (hα : 0 < α) (hr : α < r) (p : Cutoffs α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      let μ := scaledEntryLaw law n
      let s := (n : ℝ) ^ (-p.ν)
      let R := (n : ℝ) ^ (-p.ρ)
      (∫ x, |x| ^ r ∂(cond μ (belowCutoff s))) ≤
        C * (n : ℝ) ^ (p.ν * (α - r) - 1) ∧
      (∫ x, |middlePart s x| ^ r ∂(cond μ (belowCutoff R))) ≤
        C * (n : ℝ) ^ (p.ρ * (α - r) - 1) := by
  obtain ⟨_, C, _, _, hC, _, hmoment⟩ := scaledEntryLaw_truncated_rpow_bounds hα hr law
  have hν : p.ν < 1 / α := by linarith [p.ν_eq, p.b_pos]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_half_le_scaledEntryLaw_real_cutoff hα hν law)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (eventually_half_le_scaledEntryLaw_real_cutoff hα (p.ρ_lt_ν.trans hν) law)
  refine ⟨2*C, by positivity, max N₁ N₂, ?_⟩
  intro n hn hnpos
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hcut (κ : ℝ) (hκ : 1 / 2 ≤ (scaledEntryLaw law n).real (belowCutoff ((n : ℝ) ^ (-κ)))) :
      (∫ x, |x| ^ r ∂(cond (scaledEntryLaw law n) (belowCutoff ((n : ℝ) ^ (-κ))))) ≤
        2*C * (n : ℝ) ^ (κ * (α - r) - 1) := by
    have hb := integral_cond_below_abs_rpow_le (r := r) hκ
    have hupper := (hmoment n hnpos ((n : ℝ) ^ (-κ)) (Real.rpow_pos_of_pos hn' _)).1
    refine hb.trans ((mul_le_mul_of_nonneg_left hupper (by norm_num)).trans_eq ?_)
    rw [← Real.rpow_mul hn'.le, show -κ * (r - α) = κ * (α - r) by ring,
      Real.rpow_sub hn', Real.rpow_one]
    ring
  exact ⟨hcut p.ν (hN₁ n ((le_max_left _ _).trans hn)),
    (integral_cond_middlePart_abs_rpow_le (hα.trans hr)).trans
      (hcut p.ρ (hN₂ n ((le_max_right _ _).trans hn)))⟩

/-- `t`, `terms2estimate`: conditional on the label-zero cutoff, the exact
second moment of the gated small part is the Gaussian time divided by \(N\). -/
theorem integral_cond_smallPart_sq {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (n : ℕ) (hn : 0 < n) :
    (∫ x, (smallPart ((n : ℝ) ^ (-p.ν)) x) ^ 2
      ∂(cond (scaledEntryLaw law n) (belowCutoff ((n : ℝ) ^ (-p.ρ))))) =
      gaussianTime p law n / n := by
  let s := (n : ℝ) ^ (-p.ν)
  let R := (n : ℝ) ^ (-p.ρ)
  let μ := scaledEntryLaw law n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsr : s ≤ R :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith [p.ρ_lt_ν])
  have hsubs : belowCutoff s ⊆ belowCutoff R := fun x hx =>
    (show |x| < s from hx).trans_le hsr
  have hid : (fun x => (smallPart s x) ^ 2) =
      (belowCutoff s).indicator (fun x => x ^ 2) := by
    funext x
    by_cases hx : |x| < s <;> simp [smallPart, hx]
  change (∫ x, (smallPart s x)^2 ∂(cond μ (belowCutoff R))) = gaussianTime p law n / n
  rw [hid, integral_cond_real_eq_div, setIntegral_indicator (measurableSet_belowCutoff s),
    Set.inter_eq_right.mpr hsubs]
  unfold gaussianTime
  simp only [Real.rpow_eq_pow]
  change (∫ x in belowCutoff s, x^2 ∂μ) / μ.real (belowCutoff R) =
    ((n : ℝ) * (∫ x in belowCutoff s, x^2 ∂μ) / μ.real (belowCutoff R)) / (n : ℝ)
  field_simp [hn'.ne']

end LevyProbe
