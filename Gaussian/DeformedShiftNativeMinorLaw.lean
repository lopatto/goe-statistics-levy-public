module

public import Gaussian.DeformedShiftFreeStieltjes
public import Gaussian.DeformedShiftTraceReflection
public import Gaussian.SchurFluctuationAveragingNativeHighMoments

/-! The native microscopic local law transfers to every true minor in both half-planes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace LevyProbe

/-- The native continuum rectangle, reflected across the real axis. -/
def deformedShiftNativeRectangle (n : ℕ) (E₀ r δ H : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc (E₀-r/2) (E₀+r/2) ∧ |z.im| ∈ Icc ((n : ℝ)^(4*δ-1)) H}

/-- One measurable high-probability event supplies the full native law and
all one-site cavity laws on the original rectangle and its reflection. -/
theorem eventually_exists_gaussianFrom_native_minor_localLaw
    {δ A ε D : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    (hε : 0 < ε) (hD : 0 ≤ D) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
      (∀ j k, j ≠ k → symmetricFill u j k = 0) →
      ∃ G : Set (UpperEntries n), MeasurableSet G ∧ (gaussianFrom u t).real Gᶜ ≤ (n : ℝ)^(-D) ∧
        ∀ w ∈ G, ∀ z ∈ deformedShiftNativeRectangle n E₀ r δ H,
          ‖traceResolvent w z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤ W*(n : ℝ)^ε/((n : ℝ)*|z.im|) ∧
          ∀ i : Fin n, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
            (W*(n : ℝ)^ε+2)/((n : ℝ)*|z.im|) := by
  intro H
  obtain ⟨W,hW,hLL⟩ := eventually_gaussianFrom_traceResponse_arbitraryPowerTail hδ hδ₄ hA hε hD
  refine ⟨W,hW,?_⟩
  filter_upwards [hLL,eventually_gt_atTop (0:ℕ)] with n hLL hn
  intro u E₀ r η₀ t hr hr₁ hη₀ hscale hreg ht₁ ht₂ hu
  let μ := gaussianFrom u t
  let B₀ : Set (UpperEntries n) := {w | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
    ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) H, W*(n : ℝ)^ε/((n : ℝ)*η) <
      ‖traceResolvent w E η-freeStieltjes u t E η‖}
  have hProb : μ.real B₀ ≤ (n : ℝ)^(-D) := hLL u E₀ r η₀ t hr hr₁ hη₀ hscale hreg ht₁ ht₂ hu
  obtain ⟨B,hBB,hBm,hBEq⟩ := exists_measurable_superset μ B₀
  let G := Bᶜ
  have hGB : Gᶜ = B := compl_compl B
  refine ⟨G,hBm.compl,?_,?_⟩
  · rw [hGB,Measure.real_def,hBEq,← Measure.real_def]
    exact hProb
  · intro w hw z hz
    obtain ⟨hzE,hzη⟩ := hz
    have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hPosAbs := (Real.rpow_pos_of_pos hN (4*δ-1)).trans_le hzη.1
    have hNe : z.im ≠ 0 := abs_pos.mp hPosAbs
    have hwUpper (η : ℝ) (hη : η ∈ Icc ((n : ℝ)^(4*δ-1)) H) :
        ‖traceResolvent w z.re η-freeStieltjes u t z.re η‖ ≤ W*(n : ℝ)^ε/((n : ℝ)*η) :=
      le_of_not_gt fun h => hw (hBB ⟨z.re,hzE,η,hη,h⟩)
    have hFull : ‖traceResolvent w z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        W*(n : ℝ)^ε/((n : ℝ)*|z.im|) := by
      rcases lt_or_gt_of_ne hNe with h | h
      · have hUp : traceResolvent w z.re z.im = conj (traceResolvent w z.re (-z.im)) := by
          simpa only [neg_neg] using traceResolvent_reflect_height w z.re (-z.im)
        rw [deformedFreeStieltjesComplex_of_im_neg u t h,hUp,← map_sub,Complex.norm_conj,abs_of_neg h]
        exact hwUpper (-z.im) (by simpa only [abs_of_neg h] using hzη)
      · rw [deformedFreeStieltjesComplex_of_im_nonneg u t h.le,abs_of_pos h]
        exact hwUpper z.im (by simpa only [abs_of_pos h] using hzη)
    refine ⟨hFull,fun i => ?_⟩
    let m := normalizedMinorResolventTrace w i z.re z.im
    let F := traceResolvent w z.re z.im
    let M := deformedFreeStieltjesComplex u t z
    calc
      ‖m-M‖ ≤ ‖F-m‖+‖F-M‖ := by
        simpa only [sub_add_sub_cancel,norm_sub_rev m F] using norm_add_le (m-F) (F-M)
      _ ≤ 2/((n : ℝ)*|z.im|)+W*(n : ℝ)^ε/((n : ℝ)*|z.im|) :=
        add_le_add (norm_traceResolvent_sub_normalizedMinor_le_inv_abs_height w i z.re hNe) hFull
      _ = _ := by rw [← add_div,add_comm 2]

end LevyProbe
