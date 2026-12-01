module

public import Gaussian.DysonPaddedMixedConditionalTrace
public import Gaussian.DysonPaddedMixedScaleBudgets
public import Gaussian.DysonPaddedNativePoissonShift

/-! Appendix C's native column and smoothing assumptions imply the padded conditional A.7.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- With the actual two native columns, the original variance separation
and cell convention give the exact normalized padded conditional local law.
The matched chart is in compressed energy and retains the native offset. -/
theorem exists_eventually_gaussianFrom_lsyPaddedMixed_closedTimeLaw
    {δ β θ ε τ D q a l L B₁ B₂ Ux Uy c C : ℝ}
    (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2) (hβθ : β < θ) (hβε : β < ε) (hθ₁ : θ < 1)
    (hτ : 0 < τ) (hD : 0 ≤ D) (hq : 0 < q) (hq₁ : q < 1)
    (ha : 0 < a) (hl : 0 < l) (hL : 0 < L)
    (hUx : 0 ≤ Ux) (hUy : 0 ≤ Uy) (hc : 0 < c) (hC : 0 ≤ C) (k : ℕ) :
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
    ∀ {lo hi : Fin (2*n+1)} (h : lo < hi) (hmid : dysonPaddedMiddle n ∈ Icc lo hi)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (iX iY : Fin (n+1)) (hiY : iY.val = n/2)
    (outerX outerY gap E₀ G g t₀ : ℝ) (x y : Fin (n+1) → ℝ)
    (hGap : 0 ≤ gap) (hOuterX : |E₀|+1 ≤ outerX) (hOuterY : 1 ≤ outerY) (hG : 0 < G)
    (hGδ : G ≤ ((n+1:ℕ):ℝ)^(-δ)) (hg : ((n+1:ℕ):ℝ)^(δ-1) ≤ g)
    (ht₀₁ : ((n+1:ℕ):ℝ)^δ*g ≤ t₀) (ht₀₂ : t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2) (hE₀ : |E₀| ≤ G)
    (hUpX : ∀ η ≥ G, (stieltjesVector x ⟨0,η⟩).im ≤ Ux)
    (hUpY : ∀ η ≥ G, (stieltjesVector y ⟨0,η⟩).im ≤ Uy)
    (hLowX : ∀ η ∈ Icc G 11, c ≤ (stieltjesVector x ⟨0,η⟩).im)
    {fX fY : ℝ → ℝ} {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1),
    let κ := dysonPaddedEnergyScale n
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let e := N^(β-1)
    let R := κ*G
    let t₀' := κ*t₀
    let X := dysonPaddedCenteredInput iX outerX gap E₀ x
    let Y := dysonPaddedCenteredInput iY outerY gap 0 y
    let ψ := affineSpectralPosition fY (fun z => fX z-fY z) α
    let v := affineSpectralPosition Y (fun j => X j-Y j) α
    let μ := interpolationReferenceMeasure p lo hi ψ v
    (∀ j : Fin (n+1), |y j| ≤ C*(|(j.val:ℝ)-(iY.val:ℝ)|/N+e)) →
    fX (dysonPaddedMiddle n) = 0 →
    (∀ j ∈ Icc (lo:ℝ) (hi:ℝ), |fX j| ≤ R/4) →
    (∀ j ∈ Icc (lo:ℝ) (hi:ℝ), |fY j| ≤ R/4) →
    fX lo ≤ -(a*R) → fY lo ≤ -(a*R) → a*R ≤ fX hi → a*R ≤ fY hi →
    Monotone X → Monotone Y →
    (∀ j ∈ Icc lo hi, |X j-fX j| ≤ κ*e) →
    (∀ j ∈ Icc lo hi, |Y j-fY j| ≤ κ*e) →
    Measurable ψ → ContinuousOn ψ (Icc (lo:ℝ) (hi:ℝ)) → StrictMonoOn ψ (Icc (lo:ℝ) (hi:ℝ)) →
    (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), ∀ v ∈ Icc (lo:ℝ) (hi:ℝ), |ψ u-ψ v| ≤ (L/M)*|u-v|) →
    (∀ u ∈ Ioo (lo:ℝ) (hi:ℝ), DifferentiableAt ℝ ψ u ∧
      DifferentiableAt ℝ (deriv ψ) u ∧ DifferentiableAt ℝ (deriv (deriv ψ)) u ∧
      deriv ψ u ∈ Icc (l/M) (L/M) ∧
      |deriv (deriv ψ) u| ≤ B₁/(M^2*t₀') ∧
      |deriv (deriv (deriv ψ)) u| ≤ B₂/(M^3*t₀'^2)) →
    ∀ s : ℝ, 0 ≤ s → s ≤ N^(-τ)*t₀ →
      (gaussianFrom (diagonalEntries v) (κ*s)).real {A |
        ∃ E ∈ Icc (q*ψ lo) (q*ψ hi), ∃ η ∈ Icc (M^(θ-1)) (M^k),
        W*M^ε/(M*η) < ‖traceResolvent A E η-
          freeSpectralMeasureStieltjes μ (κ*s) ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ M^(-D) := by
  let d := min (1/4 : ℝ) ((1-q)*a/4)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  obtain ⟨W,hW,hTrace⟩ := exists_eventually_gaussianFrom_dysonPaddedMixed_closedTimeLaw_of_nativeAnchors
    (B₁ := B₁) (B₂ := B₂) hδ hβ hβθ hβε hθ₁ (half_pos hτ) hD hq hq₁ ha hl hL
    (by positivity : 0 ≤ 3*Ux+1) (by positivity : 0 ≤ Uy+1) (by positivity : 0 < c/3) hC k
  refine ⟨W,hW,?_⟩
  filter_upwards [hTrace,eventually_dysonPadded_mixed_margins hδ hβ hβ₁ hd hL.le] with n hTrace hMargin
  intro lo hi h hmid p hp₀ hp₁ iX iY hiY outerX outerY gap E₀ G g t₀ x y hGap hOuterX hOuterY hG
    hGδ hg ht₀₁ ht₀₂ hE₀ hUpX hUpY hLowX fX fY α hα κ N M e R t₀' X Y ψ v μ hNative hCenter
    hRangeX hRangeY hLX hLY hRX hRY hXmono hYmono hMatchX hMatchY hMeas hCont hStrict hLip hDer s hs hTime
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκB := dysonPaddedEnergyScale_bounds n
  have hR : 0 < R := mul_pos hκ hG
  have hRδ : R ≤ N^(-δ) := (mul_le_of_le_one_left hG.le hκB.2).trans hGδ
  have hG₁ : G ≤ 1 := hGδ.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (by omega : 1 ≤ n+1)) (neg_nonpos.mpr hδ.le))
  obtain ⟨hT₀,hT₁,hTr,hRoot,hSmall,he⟩ := hMargin G g t₀ hG hG₁ hg ht₀₁ ht₀₂
  have hd₁ : d ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have heR : κ*e ≤ R := he.trans (mul_le_of_le_one_left hR.le hd₁)
  obtain ⟨hXupper,hXlower⟩ := stieltjesVector_centerColumn_bounds_of_shift (by omega : 0 < n+1)
    x hG hE₀ hUpX hLowX
  have hX := dysonPadded_nativeCenterPoisson_bounds iX x hGap hOuterX hG hXupper hXlower
  have hY := dysonPadded_nativeCenterPoisson_bounds iY y hGap (E := 0) (by simpa only [abs_zero,zero_add] using hOuterY)
    hG (U := Uy) (c := (0 : ℝ)) (H := 0)
    (by simpa only [sub_zero] using hUpY) (fun η hη => (hG.not_ge (hη.1.trans hη.2)).elim)
  have hXfloor (η : ℝ) (hη : η ∈ Icc R (1/4 : ℝ)) : c/3 ≤ (stieltjesVector X ⟨0,η⟩).im :=
    hX.2 η ⟨hη.1,hη.2.trans (by linarith only [hκB.1])⟩
  have hRank := dysonPadded_scale_rank_error_le n hβ
  have ht₀ : 0 ≤ t₀ := le_of_not_gt fun hNeg =>
    (not_lt_of_ge hT₀.le) (mul_neg_of_pos_of_neg hκ hNeg)
  exact hTrace h hmid hp₀ hp₁ iY hiY outerY gap y hXmono hα hR hRδ hT₀ heR hNative hCenter
    hRangeX hRangeY hLX hLY hRX hRY hX.1 hXfloor hTr hRoot hSmall
    (fun j hj => (hMatchX j hj).trans hRank) (fun j hj => (hMatchY j hj).trans hRank)
    hYmono hY.1 hMeas hCont hStrict hLip hDer (κ*s) (mul_nonneg hκ.le hs) hT₁
    (dysonPadded_relativeClock_le n hτ.le ht₀ hTime)

end LevyProbe
