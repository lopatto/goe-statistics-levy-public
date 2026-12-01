module

public import Gaussian.DysonPaddedMixedScaleBudgets
public import Gaussian.LSYInterpolationRigidityMargins

/-! Compression preserves the strict windows needed to turn A.7 into A.8.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter

namespace LevyProbe

/-- The exact source rigidity margins at the native size imply the same
bounds with compressed time and energies and the padded rank denominator. -/
theorem eventually_dysonPadded_rigidity_margins
    {δ β ε q a d U c L : ℝ} (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2)
    (hε : 0 ≤ ε) (hε₁ : ε < 1/2) (hq : q < 1) (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) (hU : 0 ≤ U) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∀ G g t₀ T : ℝ,
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → ((n+1:ℕ):ℝ)^δ*g ≤ t₀ →
      t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → 0 ≤ T → T ≤ t₀ →
      let κ := dysonPaddedEnergyScale n
      let M := ((2*n+1:ℕ):ℝ)
      let E := κ*G
      let S := κ*T
      M^(β-1) < (1-q)*a*E ∧ Real.sqrt S < d*E ∧
        2*U*Real.sqrt S < c*L*E ∧ M^(ε-1) ≤ L*E := by
  have hMargin := (tendsto_add_atTop_nat 1).eventually
    (eventually_lsy_interpolation_rigidity_margins hδ hβ hβ₁ hε hε₁ hq
      (half_pos ha) (half_pos hd) hc hU (half_pos hL))
  filter_upwards [hMargin] with n hMargin
  intro G g t₀ T hG hG₁ hg ht₀ ht₁ hT hTime κ M E S
  obtain ⟨hb,hRoot,hMove,he⟩ := hMargin G g t₀ T hG hG₁ hg ht₀ ht₁ hTime
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hNM : N ≤ M := by dsimp [N,M]; push_cast; linarith
  have hB := dysonPaddedEnergyScale_bounds n
  have hCmp (u : ℝ) (hu : 0 ≤ u) : (u/2)*G ≤ u*E := by
    unfold E
    have h := mul_le_mul_of_nonneg_right hB.1 (mul_nonneg hu hG.le)
    nlinarith only [h]
  have hShrink : Real.sqrt S ≤ Real.sqrt T := Real.sqrt_le_sqrt
    (mul_le_of_le_one_left hT hB.2)
  have hβM : M^(β-1) ≤ N^(β-1) :=
    Real.rpow_le_rpow_of_nonpos hN hNM (by linarith only [hβ₁])
  have hεM : M^(ε-1) ≤ N^(ε-1) :=
    Real.rpow_le_rpow_of_nonpos hN hNM (by linarith only [hε₁])
  refine ⟨hβM.trans_lt (hb.trans_le ?_),hShrink.trans_lt (hRoot.trans_le (hCmp d hd.le)),
    (mul_le_mul_of_nonneg_left hShrink (by positivity)).trans_lt (hMove.trans_le ?_),
    hεM.trans (he.trans (hCmp L hL.le))⟩
  · have h := mul_le_mul_of_nonneg_left (hCmp a ha.le) (sub_nonneg.mpr hq.le)
    exact (by simpa only [mul_assoc] using h)
  · have h := mul_le_mul_of_nonneg_left (hCmp L hL.le) hc.le
    exact (by simpa only [mul_assoc] using h)

end LevyProbe
