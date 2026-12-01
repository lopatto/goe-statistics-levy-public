module

public import Local.SmallBootstrapPropagation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Fixed-height initialization at energy zero gives the complete top edge. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- `localsmallalpha`: fixing the top height and the limiting imaginary-axis
profile first gives an energy width independent of the entry law. -/
theorem exists_smallBootstrap_topEdge {α s H width radius c₀ : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : s ∈ Ioo 0 (α/2)) (p : RemovalCutoff α) (hH : 0 < H) (hWidth : 0 < width)
    (hRadius : 0 < radius) (hc₀ : 0 < c₀) (Ω₀ : AngularProfilePair) (Ω : ℝ → AngularProfilePair)
    (hMid : c₀ ≤ smallAngularMidpoint Ω₀)
    (hBranch : ∀ E : ℝ, |E| ≤ width → ‖Ω E-Ω₀‖ ≤ radius/4)
    (hCenter : ∀ law : EntryLaw α, ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
      ‖smallAngularMean (half_pos hα.1) (by linarith [hα.2] : α/2 < 1) hs.1
        (removedLawAtCutoff p law n) j 0 H hH-Ω₀‖ ≤ min (radius/4) (c₀/4)) :
    let β := α/2
    let Γ := Real.Gamma (1-β)
    ∃ d > 0, d ≤ width ∧ ∀ ε : ℝ, 0 < ε → Γ*ε ≤ c₀/2 → ε ≤ H^2 →
      ∀ law : EntryLaw α, ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, ∀ E : ℝ, |E| ≤ d →
      SmallBootstrapAdmissible (half_pos hα.1) (by dsimp [β]; linarith [hα.2] : β < 1) hs.1
        (removedLawAtCutoff p law n) j E H hH (Ω E) ε radius := by
  intro β Γ
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  let error (t : ℝ) := Γ*(4*(t/H^2)^β + 8*β*(H⁻¹)^(β-s)*(t/H^2)^s)
  have hError : Continuous error := by
    unfold error
    fun_prop (disch := first | exact hs.1.le | exact hβ.le | positivity)
  have hZero : error 0 = 0 := by simp [error,Real.zero_rpow hβ.ne',Real.zero_rpow hs.1.ne']
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, error t < min (radius/4) (c₀/4) :=
    (hZero ▸ hError.continuousAt.tendsto).eventually_lt_const
      (lt_min (by positivity) (by positivity))
  obtain ⟨d₀,hd₀,hNear₀⟩ := Metric.mem_nhds_iff.mp hNear
  let d := min width (d₀/2)
  have hd : 0 < d := lt_min hWidth (half_pos hd₀)
  refine ⟨d,hd,min_le_left _ _,fun ε hε hΕ hΕH law => ?_⟩
  filter_upwards [hCenter law] with n hSeed
  intro j E hE
  let P := removedLawAtCutoff p law n
  let γ (x : ℝ) := smallAngularMean hβ hβ₁ hs.1 P j x H hH
  have hClose : error |E| < min (radius/4) (c₀/4) := hNear₀ <| by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_abs]
    exact (hE.trans (min_le_right _ _)).trans_lt (by linarith)
  have hNorm : ‖((E:ℂ)+Complex.I*(H:ℂ))-((0:ℂ)+Complex.I*(H:ℂ))‖/(H*H) ≤ |E|/H^2 := by
    rw [zero_add,add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs,pow_two]
  have hVar : ‖γ E-γ 0‖ ≤ min (radius/4) (c₀/4) :=
    (norm_smallAngularMean_sub_le hβ hβ₁ hs.1 hs.2 P j E 0 H H hH le_rfl le_rfl hNorm).trans hClose.le
  have hCenter' : ‖γ E-Ω₀‖ ≤ min (radius/2) (c₀/2) := by
    have h := norm_add_le (γ E-γ 0) (γ 0-Ω₀)
    rw [sub_add_sub_cancel] at h
    have hSeed' : ‖γ 0-Ω₀‖ ≤ min (radius/4) (c₀/4) := hSeed j
    exact le_min (by linarith only [h,hVar.trans (min_le_left _ _),hSeed'.trans (min_le_left _ _)])
      (by linarith only [h,hVar.trans (min_le_right _ _),hSeed'.trans (min_le_right _ _)])
  have hStable : ‖γ E-Ω E‖ ≤ radius := by
    have h := norm_add_le (γ E-Ω₀) (Ω₀-Ω E)
    rw [sub_add_sub_cancel, norm_sub_rev Ω₀ (Ω E)] at h
    linarith only [h,hCenter'.trans (min_le_left _ _),hBranch E (hE.trans (min_le_left _ _)),hRadius]
  have hPositive : ε ≤ (∫ x, ((diagonalResolvent x j E H).im)^β ∂P) := by
    apply le_of_mul_le_mul_left _ hΓ
    have h := (abs_smallAngularMidpoint_le (γ E-Ω₀)).trans (hCenter'.trans (min_le_right _ _))
    rw [map_sub,show γ E = smallAngularMean hβ hβ₁ hs.1 P j E H hH from rfl,
      smallAngularMidpoint_smallAngularMean] at h
    exact hΕ.trans (by linarith only [neg_le_of_abs_le h,hMid])
  have hUpper : smallDiagonalSecondMoment P j E H ≤ ε⁻¹ := by
    have hCap (x : UpperEntries n) : ‖diagonalResolvent x j E H‖ ≤ H⁻¹ := by
      simpa only [one_div] using norm_diagonalResolvent_le_inv x j E H hH
    have hPoint (x : UpperEntries n) : ‖‖diagonalResolvent x j E H‖^2‖ ≤ (H⁻¹)^2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hCap x) 2
    have hInt : ‖smallDiagonalSecondMoment P j E H‖ ≤ (H⁻¹)^2 := by
      unfold smallDiagonalSecondMoment
      simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all P hPoint)
    have hPow : (H⁻¹)^2 ≤ ε⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ hε hΕH
    exact (Real.le_norm_self _).trans (hInt.trans hPow)
  exact ⟨hStable,hPositive,hUpper⟩

end LevyProbe
