module

public import Gaussian.ShiftHelfferIntegrable
public import Gaussian.ShiftHelfferLimit
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The scalar Helffer–Sjöstrand formula over the upper half-plane. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

private theorem exists_pos_tsupport_subset_symmetric_Ioo {g : ℝ → ℝ}
    (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ tsupport g ⊆ Ioo (-R) R := by
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport g) from hg).exists_bound_of_continuousOn
    (f := fun x : ℝ => x) continuous_id.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun x hx => abs_lt.mp ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM x hx).trans_lt (by linarith only [le_max_left M 0])

private theorem zero_of_tsupport_subset {g : ℝ → ℝ} {S : Set ℝ}
    (hg : tsupport g ⊆ S) {x : ℝ} (hx : x ∉ S) : g x = 0 := by
  by_contra h
  exact hx (hg (subset_tsupport g h))

/-- The upper-half-plane real part, with the doubled Wirtinger derivative,
has exact normalization \(\pi f(a)\). -/
theorem integral_helfferDbarTwice_resolvent_upper
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e₀ : ℝ} (he₀ : 0 < e₀) (hflat : ∀ y ∈ Ioo (-e₀) e₀, χ y = 1) (a : ℝ) :
    (∫ p in (univ : Set ℝ) ×ˢ Ioi 0,
      (helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent a p.1 p.2).re) =
      Real.pi * f a := by
  obtain ⟨A, hA, hAs⟩ := exists_pos_tsupport_subset_symmetric_Ioo hfs
  obtain ⟨H, hH, hHs⟩ := exists_pos_tsupport_subset_symmetric_Ioo hχs
  have hAs₁ : tsupport (deriv f) ⊆ Ioo (-A) A := (tsupport_deriv_subset (f := f)).trans hAs
  have hAs₂ : tsupport (deriv (deriv f)) ⊆ Ioo (-A) A :=
    (tsupport_deriv_subset (f := deriv f)).trans hAs₁
  have hHs₁ : tsupport (deriv χ) ⊆ Ioo (-H) H := (tsupport_deriv_subset (f := χ)).trans hHs
  have hf₁ : f (-A) = 0 := zero_of_tsupport_subset hAs (by simp)
  have hf₂ : f A = 0 := zero_of_tsupport_subset hAs (by simp)
  have hfd₁ : deriv f (-A) = 0 := zero_of_tsupport_subset hAs₁ (by simp)
  have hfd₂ : deriv f A = 0 := zero_of_tsupport_subset hAs₁ (by simp)
  have hχH : χ H = 0 := zero_of_tsupport_subset hHs (by simp)
  let g (p : ℝ × ℝ) :=
    (helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent a p.1 p.2).re
  have hg : Integrable g :=
    Complex.reCLM.integrable_comp (integrable_helfferDbarTwice_mul_resolvent hf hχ hfs hχs he₀ hflat a)
  have hboundary (e : ℝ) :
      (∫ x in Icc (-A) A, (helfferAlmostAnalytic f χ x e * helfferScalarResolvent a x e).im) =
        ∫ x, (helfferAlmostAnalytic f χ x e * helfferScalarResolvent a x e).im := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : x ∉ Ioo (-A) A := fun hm => hx ⟨hm.1.le, hm.2.le⟩
    simp [helfferAlmostAnalytic, zero_of_tsupport_subset hAs hx',
      zero_of_tsupport_subset hAs₁ hx']
  have hLim₁ := tendsto_integral_prod_above_zero hg (-A) A H
  have hLim₂ := tendsto_integral_helfferAlmostAnalytic_boundary
    (hf.of_le (by norm_num) : ContDiff ℝ 1 f) hfs he₀ hflat a
  have hEvent : (fun e : ℝ => ∫ p in Icc (-A) A ×ˢ Icc e H, g p) =ᶠ[𝓝[>] (0 : ℝ)]
      fun e => ∫ x, (helfferAlmostAnalytic f χ x e * helfferScalarResolvent a x e).im := by
    have heH : Iio H ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hH)
    filter_upwards [self_mem_nhdsWithin, heH] with e he hEH
    exact (integral_helfferDbarTwice_resolvent_rectangle hf hχ a
      (by linarith only [hA]) he (le_of_lt hEH) hf₁ hf₂ hfd₁ hfd₂ hχH).trans (hboundary e)
  have hrect := tendsto_nhds_unique (hLim₁.congr' hEvent) hLim₂
  suffices (∫ p in (univ : Set ℝ) ×ˢ Ioi 0, g p) =
      ∫ p in Icc (-A) A ×ˢ Ioc 0 H, g p by exact this.trans hrect
  rw [← integral_indicator (MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi),
    ← integral_indicator (measurableSet_Icc.prod measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ Icc (-A) A ×ˢ Ioc (0 : ℝ) H
  · have hp' : p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, hp.2.1⟩
    rw [indicator_of_mem hp, indicator_of_mem hp']
  · rw [indicator_of_notMem hp]
    by_cases hp' : p ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
    · rw [indicator_of_mem hp']
      by_cases hx : p.1 ∈ Icc (-A) A
      · have hy : p.2 ∉ Ioo (-H) H := fun hm => hp ⟨hx, ⟨hp'.2, hm.2.le⟩⟩
        simp [g, helfferDbarTwice, zero_of_tsupport_subset hHs hy,
          zero_of_tsupport_subset hHs₁ hy]
      · have hx' : p.1 ∉ Ioo (-A) A := fun hm => hx ⟨hm.1.le, hm.2.le⟩
        simp [g, helfferDbarTwice, zero_of_tsupport_subset hAs hx',
          zero_of_tsupport_subset hAs₁ hx', zero_of_tsupport_subset hAs₂ hx']
    · rw [indicator_of_notMem hp']

end LevyProbe
