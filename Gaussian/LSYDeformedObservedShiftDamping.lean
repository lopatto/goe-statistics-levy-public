module

public import Gaussian.DeformedShiftVarianceContourConditionalDamping
public import Gaussian.LSYOriginalShiftProfileIdentification

/-! The deformed characteristic estimate uses exactly the scalar phase in the observed factorial comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The LSY v4 Section 6 area estimate at the Appendix C
profile. Its height is between the local-law threshold and the profile
time, with the positive reserve used in the near-axis bounds. -/
def LSYDeformedNativeAreaRate (A ω₀ ω₁ : ℝ) : Prop :=
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let α := εa/4
  let δ := ω₁/200
  let ρ := (semicircleDensity 0).toNNReal
  ∀ B > (1:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    let N := (n:ℝ)
    let M := ((2*n-1:ℕ):ℝ)
    let κ := N/M
    let t₃ := N^(9*ω₁/5-1)
    let q := Real.toNNReal (M^(ω₁-1)/κ)
    let cutoff := Real.toNNReal (M^ωℓ/(N*(ρ:ℝ)))
    let r := M^(ω₁+α-1)/κ
    let R := N^(A+B+3)
    let f := deformedShiftGrowingRawHeatProfileTest q ρ cutoff r R
    let χ := scaledShiftCutoff R
    let η₀ := N^(4*δ-1)
    ∀ (u : UpperEntries n) (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 →
      N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 10 B →
      N^δ*η₀ ≤ t₃ → t₃ ≤ N^(-δ)*r₀^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ x : ℝ, |x| ≤ N^δ →
        ‖deformedShiftCharacteristicAreaResidual u t₃ f χ (N^(5*δ-1)) x‖ ≤ C*N^(-c)

set_option maxHeartbeats 600000 in
/-- The original deformed phase has the source characteristic damping.
This passes through the exact conditional regular seed and returns to
the same native scalar phase used on the observed coupling carrier. -/
theorem exists_eventually_lsy_deformedObservedShift_angularDamping
    {d A ω₀ ω₁ D : ℝ} (hd : 0 < d) (hA : 1 < A) (hD : 0 ≤ D)
    (hω₀ : ω₀ ≤ min 1 (2*d)) (hω₁ : 0 < ω₁) (hSep : ω₁ < ω₀/3)
    (hResidual : LSYDeformedNativeAreaRate A ω₀ ω₁) :
    let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
    let ωℓ := ω₁+3*εa
    let δ := ω₁/200
    let ρ := (semicircleDensity 0).toNNReal
    ∃ cV > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let t₁ := M^(ω₁-1)
      let q := (t₁/κ).toNNReal
      let cutoff := ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal
      let f := goeShiftRawHeatProfileTest q ρ cutoff (t₁*M^(εa/4)/κ)
      ∀ (u : UpperEntries (n+1)) (G g s : ℝ), 0 < G → G ≤ 1 → N^(d-1) ≤ g →
        N^d*g ≤ s → s ≤ N^(-d)*G^2 → N^(ω₀-1) ≤ s →
        RegularAt u 0 G g 10 A → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        let ζ (w : UpperEntries (n+1)) :=
          ∑ i, (f (ascendingGOEEigenvalue w i)-f (freeClassicalLocation u s i))
        ∀ x : ℝ, |x| ≤ N^δ →
          ‖charFun ((gaussianFrom u s).map ζ) x‖ ≤
            N^(-(cV/2)*x^2)+|x| *(C*N^(-c)/(2*Real.pi))+3*N^(-D) := by
  intro εa ωℓ δ ρ
  let α := εa/4
  let ω₃ := 9*ω₁/5
  have hω₀₁ := hω₀.trans (min_le_left _ _)
  have hω₀d := hω₀.trans (min_le_right _ _)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδd : δ < d := by dsimp only [δ]; linarith only [hω₁,hSep,hω₀d,hd]
  have hδ₄ : δ < 1/4 := by dsimp only [δ]; linarith only [hω₀₁,hSep]
  have hω₃₀ : ω₃ < ω₀ := by dsimp only [ω₃]; linarith only [hω₁,hSep]
  have hω₃₁ : ω₃ < 1 := hω₃₀.trans_le hω₀₁
  have hLow₃ : 5*δ < ω₃ := by dsimp only [δ,ω₃]; linarith only [hω₁]
  have hα : 0 < α := by
    dsimp only [α,εa]
    exact div_pos (lt_min (by positivity) (by linarith only [hω₁,hSep])) (by norm_num)
  have hJump : ω₁ < ωℓ := by dsimp only [ωℓ,α] at *; linarith only [hα]
  have hRgap : ω₁+α < ω₃ := by
    have h := min_le_left (ω₁/120) ((ω₀/2-ω₁)/64)
    change εa ≤ ω₁/120 at h
    dsimp only [α,ω₃]
    linarith only [h,hω₁]
  have hHeight : 5*δ+ω₃ ≤ 2*ω₁ := by dsimp only [δ,ω₃]; linarith only [hω₁]
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [Real.toNNReal_pos,semicircleDensity_zero]; positivity
  obtain ⟨cV,hcV,C,hC,c,hc,hAngular⟩ :=
    exists_eventually_lsy_deformedRaw_damping_of_areaResidual_at_seed_height (τ:=1) (σ:=δ)
      hδ hδd hδ₄ zero_lt_one hω₃₀ hLow₃ hA hD hω₁ hα hJump hRgap hω₃₁ hHeight hρ hResidual
  refine ⟨cV,hcV,C,hC,c,hc,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hAngular] with n hAngular
  intro N M κ t₁ q cutoff f u G g s hG hG₁ hg hs hsU hsω hReg hDiag ζ x hx
  obtain ⟨hTime,hCut,hRadius⟩ := lsy_nativePadded_shiftProfile_coordinates n hρ ω₁ ωℓ α
  have hAngular := hAngular u G g s hG hG₁ hg hs hsU (by simpa only [one_mul] using hsω)
    hReg hDiag (∑ j : Fin (n+1), f (freeClassicalLocation u s j)) x hx
  have hPhase (w : UpperEntries (n+1)) :
      ζ w = shiftSpectralStatistic f w-(∑ j : Fin (n+1), f (freeClassicalLocation u s j)) :=
    sum_lsyShift_classicalCompensated_eq_statistic f (freeClassicalLocation u s) w
  rw [show ζ = _ from funext hPhase]
  simpa only [← hTime,← hCut,← hRadius,Function.comp_apply] using hAngular

end LevyProbe
