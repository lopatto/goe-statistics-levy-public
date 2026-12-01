module

public import Local.PowerRegularity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Compare inverse powers by separating the small-error, large-error, and bad-denominator events. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

theorem measurable_cpow_neg_of_re_ge {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℂ} (hf : Measurable f) {p η : ℝ} (hη : 0 < η)
    (h : ∀ x, η ≤ (f x).re) : Measurable fun x => (f x) ^ (-(p : ℝ) : ℂ) := by
  let S := {z : ℂ | η ≤ z.re}
  let F (x : Ω) : S := ⟨f x,h x⟩
  have hF : Measurable F := hf.subtype_mk
  have hc : Continuous (fun z : S => (z.val) ^ (-(p : ℝ) : ℂ)) := by
    apply continuous_iff_continuousAt.2
    intro z
    have hz : z.val ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (hη.trans_le z.property))
    have he : ContinuousAt (fun w : ℂ => w ^ (-(p : ℝ) : ℂ)) z.val :=
      (Complex.hasStrictDerivAt_cpow_const hz).hasDerivAt.continuousAt
    exact he.comp continuous_subtype_val.continuousAt
  exact hc.measurable.comp hF

theorem integrable_cpow_neg_of_re_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℂ} (hf : Measurable f) {p η : ℝ} (hp : 0 ≤ p)
    (hη : 0 < η) (h : ∀ x, η ≤ (f x).re) : Integrable (fun x => (f x) ^ (-(p : ℝ) : ℂ)) μ :=
  (integrable_const (η^(-p))).mono'
    (measurable_cpow_neg_of_re_ge (p := p) hf hη h).aestronglyMeasurable
    (ae_of_all _ fun x => norm_cpow_neg_real_le_of_re_ge hp hη (h x))

/-- `diagonal`, `replacedenom`: exact good/bad partition for any probability law.
All denominators are at least `η` in real part and reach `ℓ` on the good event. -/
theorem integral_norm_cpow_neg_sub_le_good_bad {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Ω → ℂ}
    (hA : Measurable A) (hB : Measurable B) {p η ℓ v : ℝ} (hp : 0 ≤ p)
    (hη : 0 < η) (hℓ : 0 < ℓ) (hv : 0 ≤ v)
    (hlo : ∀ x, η ≤ (A x).re ∧ η ≤ (B x).re)
    {G : Set Ω} (hG : MeasurableSet G) (hHi : ∀ x ∈ G, ℓ ≤ (A x).re ∧ ℓ ≤ (B x).re) :
    (∫ x, ‖(A x) ^ (-(p : ℝ) : ℂ) - (B x) ^ (-(p : ℝ) : ℂ)‖ ∂μ) ≤
      p*ℓ^(-p-1)*v + 2*ℓ^(-p)*μ.real {x | v ≤ ‖A x-B x‖} + 2*η^(-p)*μ.real Gᶜ := by
  let D := {x | v ≤ ‖A x-B x‖}
  let F (x : Ω) := ‖(A x) ^ (-(p : ℝ) : ℂ) - (B x) ^ (-(p : ℝ) : ℂ)‖
  have hD : MeasurableSet D := measurableSet_le measurable_const (hA.sub hB).norm
  let C := p * ℓ^(-p-1)*v
  let fD := D.indicator (fun _ : Ω => 2*ℓ^(-p))
  let fG := Gᶜ.indicator (fun _ : Ω => 2*η^(-p))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGD (x : Ω) : 0 ≤ fD x := indicator_nonneg (fun _ _ => by positivity) _
  have hGG (x : Ω) : 0 ≤ fG x := indicator_nonneg (fun _ _ => by positivity) _
  have hcap (x : Ω) {a : ℝ} (ha : 0 < a) (hax : a ≤ (A x).re ∧ a ≤ (B x).re) :
      F x ≤ 2*a^(-p) :=
    (norm_sub_le _ _).trans (by
      have ha₁ := norm_cpow_neg_real_le_of_re_ge hp ha hax.1
      have hb₁ := norm_cpow_neg_real_le_of_re_ge hp ha hax.2
      linarith only [ha₁,hb₁])
  have hpt (x : Ω) : F x ≤ C + fD x + fG x := by
    by_cases hx : x ∈ G
    · have hh := hHi x hx
      by_cases hd : x ∈ D
      · have hd' : fD x = 2*ℓ^(-p) := indicator_of_mem hd _
        rw [hd']
        linarith only [hcap x hℓ hh, hC, hGG x]
      · have hm : ‖A x-B x‖ ≤ v := le_of_lt (lt_of_not_ge hd)
        have hb := norm_cpow_neg_real_sub_le_of_re_ge hp hℓ hh.1 hh.2
        have hbase : F x ≤ C := hb.trans
          (mul_le_mul_of_nonneg_left hm (by positivity))
        linarith only [hbase, hGD x, hGG x]
    · have hg' : fG x = 2*η^(-p) := indicator_of_mem hx _
      rw [hg']
      linarith only [hcap x hη (hlo x), hC, hGD x]
  have hFI : Integrable F μ :=
    ((integrable_cpow_neg_of_re_ge μ hA hp hη fun x => (hlo x).1).sub
      (integrable_cpow_neg_of_re_ge μ hB hp hη fun x => (hlo x).2)).norm
  have hDI : Integrable fD μ := (integrable_const _).indicator hD
  have hGI : Integrable fG μ := (integrable_const _).indicator hG.compl
  calc
    _ ≤ ∫ x, C + fD x + fG x ∂μ := integral_mono hFI
      (((integrable_const _).add hDI).add hGI) hpt
    _ = _ := by
      have hCI : Integrable (fun _ : Ω => C) μ := integrable_const C
      have hFirst : (∫ x, C + fD x + fG x ∂μ) =
          (∫ x, C + fD x ∂μ) + ∫ x, fG x ∂μ := integral_add (hCI.add hDI) hGI
      have hSecond : (∫ x, C + fD x ∂μ) = (∫ _ : Ω, C ∂μ) + ∫ x, fD x ∂μ :=
        integral_add hCI hDI
      rw [hFirst,hSecond]
      have hone : μ.real (Set.univ : Set Ω) = 1 := by simp [Measure.real]
      simp only [C, fD, fG, integral_const, hone,
        integral_indicator_const _ hD, integral_indicator_const _ hG.compl, smul_eq_mul, D]
      ring

/-- `replacedenom`: a single inverse power also admits a good/bad expectation bound. -/
theorem integral_norm_cpow_neg_le_good_bad {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → ℂ} (hA : Measurable A)
    {p η ℓ : ℝ} (hp : 0 ≤ p) (hη : 0 < η) (hℓ : 0 < ℓ)
    (hlo : ∀ x, η ≤ (A x).re) {G : Set Ω} (hG : MeasurableSet G)
    (hHi : ∀ x ∈ G, ℓ ≤ (A x).re) :
    (∫ x, ‖(A x) ^ (-(p : ℝ) : ℂ)‖ ∂μ) ≤ ℓ^(-p) + η^(-p)*μ.real Gᶜ := by
  let fG := Gᶜ.indicator (fun _ : Ω => η^(-p))
  have hGI : Integrable fG μ := (integrable_const _).indicator hG.compl
  have hpt (x : Ω) : ‖(A x) ^ (-(p : ℝ) : ℂ)‖ ≤ ℓ^(-p) + fG x := by
    by_cases hx : x ∈ G
    · exact (norm_cpow_neg_real_le_of_re_ge hp hℓ (hHi x hx)).trans
        (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _))
    · rw [show fG x = η^(-p) from indicator_of_mem hx _]
      exact (norm_cpow_neg_real_le_of_re_ge hp hη (hlo x)).trans
        (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ ∫ x, ℓ^(-p) + fG x ∂μ := integral_mono
      (integrable_cpow_neg_of_re_ge μ hA hp hη hlo).norm
      ((integrable_const _).add hGI) hpt
    _ = _ := by
      rw [integral_add (integrable_const _) hGI]
      have hone : μ.real (Set.univ : Set Ω) = 1 := by simp [Measure.real]
      simp only [fG, integral_const, hone,
        integral_indicator_const _ hG.compl, smul_eq_mul]
      ring

end LevyProbe
