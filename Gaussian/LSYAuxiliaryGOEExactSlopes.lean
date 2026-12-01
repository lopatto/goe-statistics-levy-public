module

public import Gaussian.LSYPaddedExactCenterSlope

/-! Exact center-rate derivatives when both initial continuum charts agree. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval

namespace LevyProbe

/-- The independent GOE comparison uses the same initial continuum chart
on both sides of the affine interpolation. Its rate-label derivative still
contains the motion of the exterior atoms. -/
theorem eventually_lsy_auxiliaryGOE_exactSlope
    {δ β a r l L B₁ B₂ c D b U B H : ℝ}
    (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2) (ha : 0 < a) (hr : 0 < r) (hr₈ : 8*r ≤ a)
    (hl : 0 < l) (hc : 0 < c) (hb : 0 < b) (hU : 0 ≤ U) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop, ∀ (G g t₀ T : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → ((n+1:ℕ):ℝ)^δ*g ≤ t₀ →
      t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 → 0 < T → T ≤ t₀ →
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let S := κ*T
      let Time := Icc (0:ℝ) S
      ∀ {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi i₀ : Fin (2*n+1)} (h : lo < hi)
        {F : ℝ → ℝ} (hF : Continuous F) (x y : Fin (2*n+1) → ℝ) (ρ₀ : ℝ),
        let z (α : ℝ) := affineSpectralPosition y (x-y) α
        let μ (α : ℝ) := interpolationReferenceMeasure p lo hi F (z α)
        ∀ hProb : ∀ α, IsProbabilityMeasure (μ α),
        let R := r*(κ*G)
        let rank := ((i₀:ℝ)+p)/M
        let γ (α s : ℝ) :=
          let _ := hProb α
          classicalSpectralLocation (fun e => (freeSpectralMeasureLaw (μ α) s).real (Iic e)) rank
        LSYMixedInterpolationChartData lo hi i₀ (fun _ => F) (κ*t₀) l L B₁ B₂ ρ₀ →
        F lo ≤ -(a*(κ*G)) → a*(κ*G) ≤ F hi →
        (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |F u| ≤ κ*G/16) →
        (∀ α ∈ Icc (0:ℝ) 1, Monotone (z α) ∧ (∀ i ∈ Icc lo hi, |z α i-F i| ≤ M^(β-1)) ∧
          let _ := hProb α
          CanonicalMixedBulkWindow (μ α) 0 R S (κ*t₀) c D b U B ρ₀ ∧ (μ α).real (Iic 0) = rank) →
        (∀ i, |x i| ≤ M^H) → (∀ i, |y i| ≤ M^H) →
        ∀ rate : I → C(Time,ℝ),
          (∀ α : I, ∀ t : Time, 0 < t.val →
            rate α t = (freeSpectralMeasureStieltjes (μ α.val) t.val ((γ α.val t.val):ℂ)).re) →
          ∃ slope : I → ℝ → ℝ,
            Continuous (fun v : I × Ioc (0:ℝ) S => slope v.1 v.2.val) ∧
            (∀ α : I, ∀ t : Time, 0 < t.val →
              HasDerivWithinAt (fun b => rate (projIcc 0 1 zero_le_one b) t) (slope α t.val) (Icc 0 1) α.val) ∧
            ∀ α : I, ∀ t ∈ Ioc (0:ℝ) S, |slope α t| ≤ M^(H+2) := by
  filter_upwards [eventually_lsy_padded_exactCenterSlope (δ:=δ) (β:=β) (a:=a) (r:=r)
    (l:=l) (L:=L) (B₁:=B₁) (B₂:=B₂) (c:=c) (D:=D) (b:=b) (U:=U) (B:=B) (H:=H)
    hδ hβ hβ₁ ha hr hr₈ hl hc hb hU hB hH] with n hSlope
  intro G g t₀ T hG hG₁ hg ht₀ hUpper hT hShort M κ S Time p hp₀ hp₁ lo hi i₀ h F hF x y ρ₀ z μ hProb R rank γ
    hSmooth hLeft hRight hInside hData hx hy rate hRate
  have hConst (α : ℝ) : affineSpectralPosition F (fun v => F v-F v) α = F := by
    funext u
    simp only [affineSpectralPosition,sub_self,mul_zero,add_zero]
  have hConst' : (fun α : ℝ => affineSpectralPosition F (fun v => F v-F v) α) = fun _ => F := by
    funext α
    exact hConst α
  have hS := hSlope G g t₀ T hG hG₁ hg ht₀ hUpper hT hShort hp₀ hp₁ (i₀:=i₀) h hF hF x y ρ₀
  dsimp only at hS
  rw [hConst'] at hS
  refine hS hSmooth (fun α hα => ?_) hx hy rate (fun α t ht => ?_)
  · obtain ⟨hMono,hMatch,hBulk,hMass⟩ := hData α hα
    simp only [hConst]
    exact ⟨hLeft,hRight,hMono,hMatch,hInside,hBulk,hMass⟩
  · simp only [hConst]
    exact hRate α t ht

end LevyProbe
