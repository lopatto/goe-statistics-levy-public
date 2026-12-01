module

public import Gaussian.DysonPaddedMixedBroadAnchors
public import Gaussian.DysonPaddedMixedAnchorScale

/-! The exact initial poles for Appendix C's normalized padded mixed reference.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- In padded dimensions the genuine native GOE rank envelope gives
the required broad lower pole. The actual shared chart then supplies
the local density and squared-pole estimates with its compressed smoothing time. -/
theorem exists_eventually_dysonPaddedMixed_referencePoles
    {δ β q a l L B₁ B₂ Ux Uy c C : ℝ}
    (hδ : 0 < δ) (hβ : 0 ≤ β) (hq : 0 < q) (hq₁ : q < 1)
    (ha : 0 < a) (hl : 0 < l) (hL : 0 < L) (hUx : 0 ≤ Ux) (hUy : 0 ≤ Uy) (hc : 0 < c) (hC : 0 ≤ C) :
    let d := min (1/4 : ℝ) ((1-q)*a/4)
    ∃ U P V : ℝ, 0 < U ∧ 0 < P ∧ 0 < V ∧
    ∀ᶠ n : ℕ in atTop,
    ∀ {lo hi : Fin (2*n+1)} (h : lo < hi) (hmid : dysonPaddedMiddle n ∈ Icc lo hi)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (iY : Fin (n+1)) (hiY : iY.val = n/2) (outer gap : ℝ) (y : Fin (n+1) → ℝ)
    {X : Fin (2*n+1) → ℝ} (hXmono : Monotone X)
    {fX fY : ℝ → ℝ} {α G t₀ e : ℝ} (hα : α ∈ Icc (0:ℝ) 1)
    (hG : 0 < G) (hGδ : G ≤ ((n+1:ℕ):ℝ)^(-δ)) (ht₀ : 0 < t₀)
    (he : dysonPaddedEnergyScale n*e ≤ G)
    (hNative : ∀ j : Fin (n+1),
      |y j| ≤ C*(|(j.val:ℝ)-(iY.val:ℝ)|/((n+1:ℕ):ℝ)+e))
    (hCenter : fX (dysonPaddedMiddle n) = 0)
    (hRangeX : ∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |fX u| ≤ G/4)
    (hRangeY : ∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |fY u| ≤ G/4)
    (hLX : fX lo ≤ -(a*G)) (hLY : fY lo ≤ -(a*G))
    (hRX : a*G ≤ fX hi) (hRY : a*G ≤ fY hi)
    (hUpX : ∀ η ≥ G, (stieltjesVector X ⟨0,η⟩).im ≤ Ux)
    (hLowX : ∀ η ∈ Icc G (1/4 : ℝ), c ≤ (stieltjesVector X ⟨0,η⟩).im),
    let M := ((2*n+1:ℕ):ℝ)
    let b := M^(β-1)
    let r := d*G
    let Y := dysonPaddedCenteredInput iY outer gap 0 y
    let ψ := affineSpectralPosition fY (fun z => fX z-fY z) α
    let v := affineSpectralPosition Y (fun j => X j-Y j) α
    let μ := interpolationReferenceMeasure p lo hi ψ v
    t₀ ≤ r → 3*Real.sqrt t₀ ≤ r → b+L/M ≤ r →
    (∀ j ∈ Icc lo hi, |X j-fX j| ≤ b) →
    (∀ j ∈ Icc lo hi, |Y j-fY j| ≤ b) →
    Monotone Y → (∀ η ≥ G, (stieltjesVector Y ⟨0,η⟩).im ≤ Uy) →
    Measurable ψ → ContinuousOn ψ (Icc (lo:ℝ) (hi:ℝ)) → StrictMonoOn ψ (Icc (lo:ℝ) (hi:ℝ)) →
    (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), ∀ v ∈ Icc (lo:ℝ) (hi:ℝ), |ψ u-ψ v| ≤ (L/M)*|u-v|) →
    (∀ u ∈ Ioo (lo:ℝ) (hi:ℝ), DifferentiableAt ℝ ψ u ∧
      DifferentiableAt ℝ (deriv ψ) u ∧ DifferentiableAt ℝ (deriv (deriv ψ)) u ∧
      deriv ψ u ∈ Icc (l/M) (L/M) ∧
      |deriv (deriv ψ) u| ≤ B₁/(M^2*t₀) ∧
      |deriv (deriv (deriv ψ)) u| ≤ B₂/(M^3*t₀^2)) →
    Monotone v ∧ (∀ j ∈ Icc lo hi, |v j-ψ j| ≤ b) ∧
      (∀ j ∈ Icc (lo:ℝ) (hi:ℝ), |ψ j| ≤ G/4) ∧ ψ lo ≤ -(a*G) ∧ a*G ≤ ψ hi ∧
      ∀ E ∈ Icc (q*ψ lo) (q*ψ hi), ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ Real.sqrt t₀ →
        (spectralMeasureStieltjes μ w).im ≤ U ∧ ‖∫ z, (spectralCauchyKernel w z)^2 ∂μ‖ ≤ P/t₀ ∧
        (∀ u ∈ Ioc (0 : ℝ) r, (2/L)*u ≤ μ.real (Icc (w.re-u) (w.re+u))) ∧
        (w.im ≤ 11 → V ≤ (spectralMeasureStieltjes μ w).im) := by
  intro d
  obtain ⟨D,η₀,hD,hη₀,hη₁,hTail,hScale⟩ := exists_eventually_dysonPaddedMixed_anchorScale hδ hUx hc
  let J := max D (C*(2*D*Ux+1))
  let Ubase := 8*(Ux+Uy)
  let Vbase := (η₀*(c/(2*(J^2+1)))/11)/2
  let K := max 0 (max (1/l) (max (B₁/l^3) ((3*B₁^2+L*B₂)/l^5)))
  let U := (1/l)*Real.pi+2*((3/d)*Ubase)
  let P := K*(Real.pi+6)+2*U
  let V := min ((2/L)*d/2) (Vbase/3)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hUbase : 0 ≤ Ubase := by unfold Ubase; positivity
  have hVbase : 0 < Vbase := by unfold Vbase; positivity
  have hK : 0 ≤ K := le_max_left _ _
  have hU : 0 < U := by unfold U; positivity
  have hP : 0 < P := by unfold P; positivity
  have hV : 0 < V := lt_min (by positivity) (by positivity)
  refine ⟨U,P,V,hU,hP,hV,?_⟩
  filter_upwards [hScale] with n hScale
  intro lo hi h hmid p hp₀ hp₁ iY hiY outer gap y X hXmono fX fY α G t₀ e hα hG hGδ ht₀ he hNative
    hCenter hRangeX hRangeY hLX hLY hRX hRY hUpX hLowX M b r Y ψ v μ ht₀r hRoot hSmall
    hMatchX hMatchY hYmono hUpY hMeas hCont hStrict hLip hDer
  obtain ⟨hGη,hLeft,hRight,hRadius⟩ := hScale iY hiY
  have hM : 0 < M := by unfold M; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hr4 : r ≤ G/4 := (mul_le_mul_of_nonneg_right (min_le_left _ _) hG.le).trans_eq (by ring)
  have hRmargin : r ≤ (1-q)*(a*G)/4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hG.le).trans_eq (by ring)
  have hbr : b ≤ r := hSmall.trans' (le_add_of_nonneg_right (by positivity))
  have hbm : b ≤ a*G := by
    refine (hbr.trans hRmargin).trans ?_
    nlinarith only [mul_nonneg hq.le (mul_nonneg ha.le hG.le),mul_pos ha hG]
  have hrg : G/4+b ≤ G := by linarith only [hbr.trans hr4,hG]
  have hMargin : b+Real.sqrt t₀+r < (1-q)*(a*G) := by
    nlinarith only [hbr,hRoot,hRmargin,show 0 < (1-q)*(a*G) by positivity]
  have hAnch := dysonPadded_mixedReference_broadAnchors (r := n/4) hp₀ hp₁ h hmid iY hLeft hRight outer gap y hXmono hα hG
    (hGδ.trans hGη) (hη₁.trans (by norm_num : (1/4 : ℝ) ≤ 11)) hD hUx hUy hc hC he
    hRadius hTail hNative hb (by positivity : 0 ≤ L/M) (hSmall.trans hr4) hbm hrg
    hCenter hRangeX hRangeY hLX hLY hRX hRY hMatchX hUpX
    (fun η hη => hLowX η ⟨hη.1,hη.2.trans hη₁⟩) hYmono hMatchY hUpY hMeas hLip
  have hGeom := affineInterpolation_initialGeometry h.le (sub_nonneg.mpr hα.2) (sub_le_self _ hα.1)
    hXmono hYmono hMatchX hMatchY hRangeX hRangeY hLX hLY hRX hRY
  simp only [affineSpectralPosition_swap] at hGeom
  have hh : (lo:ℝ) ≤ (hi:ℝ) := by exact_mod_cast h.le
  have hWinL : -G ≤ ψ lo := by
    have hB := (abs_le.mp (hGeom.2.2.1 lo ⟨le_rfl,hh⟩)).1
    linarith only [hB,hG]
  have hWinR : ψ hi ≤ G := (abs_le.mp (hGeom.2.2.1 hi ⟨hh,le_rfl⟩)).2.trans (by linarith only [hG])
  refine ⟨hGeom.1,hGeom.2.1,hGeom.2.2.1,hGeom.2.2.2.1,hGeom.2.2.2.2.1,?_⟩
  intro E hE w hw hW
  have hPole := interpolationReference_initial_pole_bounds hp₀ hp₁ h hMeas v hCont hStrict ht₀ ht₀r (hr4.trans (by linarith only [hG]))
    hl hL hUbase hVbase hq₁.le hb hMargin hGeom.2.2.2.1 hGeom.2.2.2.2.1 hWinL hWinR
    hGeom.2.2.2.2.2.1 hGeom.2.2.2.2.2.2 hLip hDer hAnch.1 E hE w hw hW
  have hRatio : 3*G/r = 3/d := by unfold r; field_simp [hG.ne',hd.ne'] <;> ring
  have hFrac : (2/L)*r/(2*G) = (2/L)*d/2 := by unfold r; field_simp [hG.ne',hL.ne'] <;> ring
  rw [hRatio] at hPole
  refine ⟨hPole.1,hPole.2.1,hPole.2.2.1,?_⟩
  intro hTop
  have hFloor := hPole.2.2.2 11 hTop hAnch.2
  rwa [hFrac] at hFloor

end LevyProbe
