module

public import Gaussian.DysonPaddedCenterRateMargin
public import Gaussian.InterpolationCenterRateLabelDerivative

/-! The padded observed center rate has the original positive-time label derivative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval

namespace LevyProbe

/-- The true compressed chart and observed logarithmic rate have the
source label derivative on every positive time. The polynomial estimate
uses only the original smoothing lower bound and the support of
the two padded endpoint arrays. -/
theorem eventually_lsy_padded_exactCenterSlope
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
        {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
        (x y : Fin (2*n+1) → ℝ) (ρ₀ : ℝ),
        let ψ (α : ℝ) := affineSpectralPosition Y (fun u => X u-Y u) α
        let z (α : ℝ) := affineSpectralPosition y (x-y) α
        let μ (α : ℝ) := interpolationReferenceMeasure p lo hi (ψ α) (z α)
        let _hProb (α : ℝ) : IsProbabilityMeasure (μ α) :=
          isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h
            (measurable_affineSpectralPosition hY.measurable (hX.sub hY).measurable α) (z α)
        let R := r*(κ*G)
        let level := ((i₀:ℝ)+p)/M
        let Γ α s := classicalSpectralLocation (fun e => (freeSpectralMeasureLaw (μ α) s).real (Iic e)) level
        LSYMixedInterpolationChartData lo hi i₀ ψ (κ*t₀) l L B₁ B₂ ρ₀ →
        (∀ α ∈ Icc (0:ℝ) 1, ψ α lo ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ ψ α hi ∧
          Monotone (z α) ∧ (∀ i ∈ Icc lo hi, |z α i-ψ α i| ≤ M^(β-1)) ∧
          (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |ψ α u| ≤ κ*G/16) ∧
          CanonicalMixedBulkWindow (μ α) 0 R S (κ*t₀) c D b U B ρ₀ ∧
          (μ α).real (Iic 0) = level) →
        (∀ i, |x i| ≤ M^H) → (∀ i, |y i| ≤ M^H) →
        ∀ rate : I → C(Time,ℝ),
          (∀ α : I, ∀ t : Time, 0 < t.val →
            rate α t = (freeSpectralMeasureStieltjes (μ α.val) t.val ((Γ α.val t.val):ℂ)).re) →
          ∃ slope : I → ℝ → ℝ,
            Continuous (fun v : I × Ioc (0:ℝ) S => slope v.1 v.2.val) ∧
            (∀ α : I, ∀ t : Time, 0 < t.val →
              HasDerivWithinAt (fun b => rate (projIcc 0 1 zero_le_one b) t) (slope α t.val) (Icc 0 1) α.val) ∧
            ∀ α : I, ∀ t ∈ Ioc (0:ℝ) S, |slope α t| ≤ M^(H+2) := by
  obtain ⟨K,hK,hSlope⟩ := exists_interpolation_centerRate_labelDerivative
    (L:=L) (B₁:=B₁) (B₂:=B₂) hl hc hb hU hB
  have hMTop : Tendsto (fun n : ℕ => (((2*n+1:ℕ):ℝ))) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  filter_upwards [eventually_dysonPadded_centerRate_margin hδ hβ hβ₁ ha hr₈,
    hMTop.eventually_ge_atTop (2*K)] with n hMargins hLarge
  intro G g t₀ T hG hG₁ hg hLower hUpper hT hShort M κ S Time p hp₀ hp₁ lo hi i₀ h
    X Y hX hY x y ρ₀ ψ z μ hProb R level Γ hChart hData hx hy rate hRate
  let N := ((n+1:ℕ):ℝ)
  obtain ⟨hBase,hBase₁,hMargin⟩ := hMargins G g t₀ T hG hG₁ hg hLower hUpper hShort
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 1 ≤ n+1)
  have hM₁ : 1 ≤ M := by dsimp only [M]; exact_mod_cast (by omega : 1 ≤ 2*n+1)
  have hN := zero_lt_one.trans_le hN₁
  have hM := zero_lt_one.trans_le hM₁
  have hκ := dysonPaddedEnergyScale_pos n
  have hκG : κ*G ≤ 1 := (mul_le_of_le_one_left hG.le (dysonPaddedEnergyScale_bounds n).2).trans hG₁
  have hS : 0 < S := mul_pos hκ hT
  have hR : 0 < R := mul_pos hr (mul_pos hκ hG)
  have hBaseLo : 1 ≤ M*(κ*t₀) := by
    have hScale : M*κ = N := mul_dysonPaddedEnergyScale n
    have hB : N^δ*N^(δ-1) ≤ t₀ := (mul_le_mul_of_nonneg_left hg
      (Real.rpow_nonneg hN.le _)).trans hLower
    have hB' := mul_le_mul_of_nonneg_left hB hN.le
    have hEq : N*(N^δ*N^(δ-1)) = N^(2*δ) := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN,← Real.rpow_add hN]
      congr 1
      ring
    rw [hEq] at hB'
    rw [← mul_assoc,hScale]
    exact (Real.one_le_rpow hN₁ (by positivity : 0 ≤ 2*δ)).trans hB'
  have hBaseInv : (κ*t₀)⁻¹ ≤ M := by
    rw [← one_div,div_le_iff₀ hBase]
    exact hBaseLo
  let V := 2*M^H
  have hV : 1 ≤ V := by
    have h := Real.one_le_rpow hM₁ hH
    dsimp only [V]
    linarith only [h]
  have hVParticle (i : Fin (2*n+1)) : |(x-y) i| ≤ V := by
    change |x i-y i| ≤ 2*M^H
    have hTri : |x i-y i| ≤ |x i|+|y i| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (x i) 0 (y i)
    linarith only [hTri,hx i,hy i]
  have hVChart (u : ℝ) (hu : u ∈ Icc (lo:ℝ) (hi:ℝ)) : |X u-Y u| ≤ V := by
    have hZero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have hOne : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have hY' : |Y u| ≤ κ*G/16 := by
      simpa only [ψ,affineSpectralPosition,zero_mul,add_zero] using (hData 0 hZero).2.2.2.2.1 u hu
    have hX' : |X u| ≤ κ*G/16 := by
      rw [← show ψ 1 u = X u by dsimp [ψ,affineSpectralPosition]; ring]
      exact (hData 1 hOne).2.2.2.2.1 u hu
    have hTri : |X u-Y u| ≤ |X u|+|Y u| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (X u) 0 (Y u)
    linarith only [hTri,hX',hY',hκG,hV]
  obtain ⟨d,hJoint,hDiff,hD⟩ := hSlope hp₀ hp₁ h hX hY y (x-y) hBase hBase₁ hS hR hV hMargin hChart
    (fun α hα => ⟨(hData α hα).1,(hData α hα).2.1,(hData α hα).2.2.1,
      (hData α hα).2.2.2.1 lo ⟨le_rfl,h.le⟩,(hData α hα).2.2.2.1 hi ⟨h.le,le_rfl⟩⟩)
    hVChart hVParticle (fun α hα => (hData α hα).2.2.2.2.2.1)
    (fun α hα => (hData α hα).2.2.2.2.2.2) rate hRate
  refine ⟨d,hJoint,hDiff,?_⟩
  intro α t ht
  have hSize : 2*K ≤ M := hLarge
  calc
    _ ≤ K*V/(κ*t₀) := hD α t ht
    _ ≤ K*V*M := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hBaseInv (mul_nonneg hK (zero_le_one.trans hV))
    _ = (2*K)*M^(H+1) := by
      rw [Real.rpow_add hM,Real.rpow_one]
      dsimp only [V]
      ring
    _ ≤ M*M^(H+1) := mul_le_mul_of_nonneg_right hSize (Real.rpow_nonneg hM.le _)
    _ = M^(H+2) := by
      nth_rw 1 [← Real.rpow_one M]
      rw [← Real.rpow_add hM]
      congr 1
      ring

end LevyProbe
