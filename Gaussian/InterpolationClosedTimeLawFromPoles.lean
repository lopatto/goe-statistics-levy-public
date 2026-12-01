module

public import Gaussian.InterpolationTraceClosedTime
public import Gaussian.InterpolationPhysicalTraceFloor
public import Gaussian.InterpolationScaleBudgets

/-! Uniform initial Poisson bounds give the full conditional law at the original microscopic heights. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Given the actual local initial poles, the source time separation and
microscopic rank approximation discharge all closed-time Gaussian budgets. -/
theorem exists_eventually_gaussianFrom_interpolationClosedTimeLaw_of_poles
    {β θ ε ω L U c B q : ℝ}
    (hβ : 0 ≤ β) (hβθ : β < θ) (hθε : β < ε) (hθ₁ : θ < 1)
    (hω : 0 < ω) (hL : 0 ≤ L) (hU : 0 ≤ U) (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (k : ℕ) :
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (D : UpperEntries n) (s t₀ l r p : ℝ)
      (lo hi : Fin n) (ψ : ℝ → ℝ),
      0 ≤ p → p ≤ 1 → lo < hi → Measurable ψ →
      (∀ i j, i ≠ j → symmetricFill D i j = 0) →
      l < r → r-l ≤ 1 → 0 ≤ s → 0 < t₀ → t₀ ≤ 1 → s ≤ (n : ℝ)^(-ω)*t₀ →
      (∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
        |ψ x-ψ y| ≤ (L/(n : ℝ))*|x-y|) →
      (∀ i ∈ Icc lo hi, |symmetricFill D i i-ψ i| ≤ (n : ℝ)^(β-1)) →
      let μ := interpolationReferenceMeasure p lo hi ψ (fun i => symmetricFill D i i)
      (∀ E ∈ Icc l r, ∀ v : ℂ, 0 < v.im → |v.re-E| ≤ Real.sqrt s →
        (spectralMeasureStieltjes μ v).im ≤ U ∧ ‖∫ x, (spectralCauchyKernel v x)^2 ∂μ‖ ≤ B/t₀ ∧
        (v.im ≤ 11 → c ≤ (spectralMeasureStieltjes μ v).im)) →
      (gaussianFrom D s).real {y | ∃ E ∈ Icc l r, ∃ η ∈ Icc ((n : ℝ)^(θ-1)) ((n : ℝ)^k),
        W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-
          freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ (n : ℝ)^(-q) := by
  let A := max 2 (max (2/c) (U+c/2))
  let H := 1/(16*A^2)
  have hA : 2 ≤ A := le_max_left _ _
  have hA₀ : 0 < A := (by norm_num : 0 < (2 : ℝ)).trans_le hA
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    apply (div_le_one (by positivity : 0 < 16*A^2)).2
    nlinarith only [pow_le_pow_left₀ (by norm_num : 0 ≤ (2 : ℝ)) hA 2]
  have hAL : 1/A ≤ c/2 := by
    have hA' : 2/c ≤ A := (le_max_left (2/c) (U+c/2)).trans (le_max_right (2 : ℝ) _)
    have h : 2 ≤ A*c := (div_le_iff₀ hc).1 hA'
    apply (div_le_iff₀ hA₀).2
    linarith only [h]
  have hAU : U+c/2 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  let V := max U H⁻¹
  let K := max 1 L
  have hV : 0 ≤ V := hU.trans (le_max_left _ _)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let δ := θ/4
  have h₄ : 4*δ = θ := by unfold δ; ring
  have hδ : 0 < δ := by unfold δ; linarith only [hβ,hβθ]
  have hδ₄ : δ < 1/4 := by unfold δ; linarith only [hθ₁]
  have hε : 0 < ε := hβ.trans_lt hθε
  obtain ⟨W,hW,hLaw⟩ :=
    eventually_gaussianFrom_traceResponse_interpolationReference_closedTime hδ hδ₄ hA hε hq k
  have hDecay := ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ₁)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_le_const hH
  refine ⟨W,hW,?_⟩
  filter_upwards [hLaw,eventually_ge_atTop (1 : ℕ),hDecay,
    eventually_interpolation_matching_budgets hβ hβθ hθε hK hV hc,
    eventually_interpolation_small_time_budgets hω hB hH] with n hLaw hn hDecay hMatch hSmall
  intro D s t₀ l r p lo hi ψ hp₀ hp₁ h hψ hD hlr hWidth hs ht₀ ht₁ hT hLip hRanks μ hPole
  let N := (n : ℝ)
  let b := N^(β-1)
  let L' := L/N
  let B' := B/t₀
  let η₀ := N^(θ-1)
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hη : 0 < η₀ := by unfold η₀; positivity
  have hηH : η₀ ≤ H := by
    simpa only [η₀,N,Function.comp_apply,neg_sub] using hDecay
  have hb : 0 ≤ b := by positivity
  have hL' : 0 ≤ L' := by positivity
  obtain ⟨hSmallB,hSmallT⟩ := hSmall s t₀ B' hs ht₀ ht₁ hT le_rfl
  obtain ⟨hWidth',hError',hSize'⟩ := hMatch b L'
    (by unfold b; exact le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    (div_le_div_of_nonneg_right (le_max_right _ _) hN.le)
  have hSU : 4*(b+L')*U ≤ 4*(b+L')*V :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hErr : 4*(b+L')*U/η₀ ≤ c/8 :=
    (div_le_div_of_nonneg_right hSU hη.le).trans hError'
  have hHSize : 4*(b+L') ≤ H*(N^ε/N) := by
    have hW := (mul_le_mul_of_nonneg_left (le_max_right U H⁻¹) (show 0 ≤ 4*(b+L') by positivity)).trans hSize'
    rw [← div_eq_mul_inv] at hW
    exact ((div_le_iff₀ hH).1 hW).trans_eq (mul_comm _ _)
  have hSqrt : Real.sqrt s ≤ H := by
    rw [Real.sqrt_le_iff]
    exact ⟨hH.le,hSmallT.trans (half_le_self (sq_nonneg _))⟩
  have hMat : Icc ((l+r)/2-(r-l)/2) ((l+r)/2+(r-l)/2) = Icc l r := by
    rw [show (l+r)/2-(r-l)/2=l by ring,show (l+r)/2+(r-l)/2=r by ring]
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hψ _
  have hLow (E : ℝ) (hE : E ∈ Icc l r) (η : ℝ) (hη' : η ∈ Icc η₀ H) :
      c ≤ (freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)).im := by
    have hHt : η+Real.sqrt s ≤ 11 := by linarith only [hη'.2,hSqrt,hH₁]
    exact (interpolationPhysicalTrace_im_bounds μ hs (hη.trans_le hη'.1) hHt
      (fun v hv hv' hvH => ⟨(hPole E hE v hv hv').2.2 hvH,(hPole E hE v hv hv').1⟩)).1
  rw [h₄] at hLaw
  have hResult := hLaw D ((l+r)/2) (r-l) s (N^k) p lo hi ψ b L' B' U c hp₀ hp₁ h hψ hD
    (sub_pos.mpr hlr) hWidth hs hSmallT hL' hb hU hc hηH (hH₁.trans (one_le_pow₀ hN₁))
    le_rfl hLip hRanks hWidth' hSmallB hErr hAL hAU (hSU.trans hSize') hHSize
  rw [hMat] at hResult
  exact hResult hLow (fun E hE v hv hShift => ⟨(hPole E hE v hv hShift).1,(hPole E hE v hv hShift).2.1⟩)

end LevyProbe
