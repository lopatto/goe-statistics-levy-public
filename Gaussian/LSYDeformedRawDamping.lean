module

public import Gaussian.LSYDeformedConditionalDamping
public import Gaussian.LSYDeformedLastIncrementScale
public import Gaussian.LSYDeformedShiftCutoff

/-! The actual raw mesoscopic shift satisfies the conditional characteristic bound.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- The actual deformed shift uses the untreated native primitive. Its
characteristic damping follows from the Section 6 bound for the compact
test centered at each regular seed's own mean. The original deterministic
centering and the rare spectral and regularity failures are exact. -/
theorem exists_eventually_lsy_deformedRaw_damping
    {d δ τ ω₀ ω₃ A D : ℝ} (hδ : 0 < δ) (hδd : δ < d) (hδ₄ : δ < 1/4)
    (hτ : 0 < τ) (hGap : ω₃ < ω₀) (hLowPower : 5*δ < ω₃) (hA : 1 < A) (hD : 0 ≤ D) :
    ∃ B > 1, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₃ := N^(ω₃-1)
      let R := N^(A+B+3)
      let low := N^(4*δ-1)
      ∀ (u : UpperEntries n) (G g s : ℝ), 0 < G → G ≤ 1 → N^(d-1) ≤ g →
        N^d*g ≤ s → s ≤ N^(-d)*G^2 → τ*N^(ω₀-1) ≤ s →
        RegularAt u 0 G g 10 A → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        ∀ {time density cutoff : ℝ≥0}, 0 < time → 0 < density → 0 < cutoff →
        ∀ (r a ξ damping : ℝ), 0 ≤ damping →
          let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
          let g₀ := goeShiftRawHeatProfileTest time density cutoff r
          (∀ (x : UpperEntries n), RegularAt x 0 (G/2) low 10 B →
            (∀ i j, i ≠ j → symmetricFill x i j = 0) →
            N^(δ-1) ≤ low → N^(2*δ)*low < G/2 →
            N^δ*low ≤ t₃ → t₃ ≤ N^(-δ)*(G/2)^2 →
            let μ := gaussianFrom x t₃
            let mean := ∫ w, shiftSpectralStatistic f w ∂μ
            ‖charFun (μ.map (fun w => shiftSpectralStatistic f w-mean)) ξ‖ ≤ damping) →
          ‖charFun ((gaussianFrom u s).map (fun w => shiftSpectralStatistic g₀ w-a)) ξ‖ ≤ damping+3*N^(-D) := by
  obtain ⟨B,hB,hBound⟩ := exists_eventually_lsy_deformedConditional_damping hδ hδd hδ₄ hτ hGap hA hD
  have hD₀ : 0 < d := hδ.trans hδd
  have hAB : 1 < A+B := by linarith only [hA,hB]
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hBound,
    eventually_norm_charFun_gaussianFrom_growingRaw_sub_raw_le (D:=D) hAB,
    eventually_lsy_deformedLastIncrementScale hδ hδd hτ hGap hLowPower] with n hn hBound hCut hScale
  intro N t₃ R low u G g s hG hG₁ hg hsLo hsHi hsClock hu hDiag time density cutoff ht hρ hc r a ξ damping
    hDamping f g₀ hConditional
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hg₀).trans_le hsLo
  have hGsq : G^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hG.le hG₁ 2
  have hs₁ : s ≤ 1 := hsHi.trans ((mul_le_of_le_one_left (sq_nonneg G)
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hD₀.le))).trans hGsq)
  obtain ⟨_,_,hLow,hWall,hTlow,hTup,_⟩ := hScale G g s hG hG₁ hg hsLo hsHi hsClock
  have hf : Measurable f := ((contDiff_scaledShiftCutoff R).continuous.mul
    (continuous_goeShiftRawHeatProfileTest ht hρ hc r)).measurable
  have hH : ‖charFun ((gaussianFrom u s).map (shiftSpectralStatistic f)) ξ‖ ≤ damping+N^(-D) := by
    apply hBound u G g s hG hG₁ hg hsLo hsHi hsClock hu hDiag f hf ξ damping hDamping
    intro x hx hDiagonal
    let μ := gaussianFrom x t₃
    let mean := ∫ w, shiftSpectralStatistic f w ∂μ
    rw [← norm_charFun_map_statistic_sub_const μ (measurable_shiftSpectralStatistic hf) mean]
    exact hConditional x hx hDiagonal hLow hWall hTlow hTup
  have hUcap : ‖Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (symmetricFill u)‖ ≤ N^(A+B) :=
    hu.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hB]))
  let x := charFun ((gaussianFrom u s).map (fun w => shiftSpectralStatistic f w-a)) ξ
  let y := charFun ((gaussianFrom u s).map (fun w => shiftSpectralStatistic g₀ w-a)) ξ
  have hx : ‖x‖ ≤ damping+N^(-D) := by
    dsimp only [x]
    exact (norm_charFun_map_statistic_sub_const (gaussianFrom u s) (measurable_shiftSpectralStatistic hf) a ξ).le.trans hH
  have hClose : ‖y-x‖ ≤ 2*N^(-D) := by
    rw [norm_sub_rev]
    exact hCut u s hs.le hs₁ hUcap ht hρ hc r a ξ
  calc
    ‖y‖ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y-x‖+‖x‖ := norm_add_le _ _
    _ ≤ 2*N^(-D)+(damping+N^(-D)) := add_le_add hClose hx
    _ = _ := by ring

end LevyProbe
