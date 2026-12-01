module

public import Gaussian.DysonPaddedMixedReferencePoles
public import Gaussian.InterpolationClosedTimeLawFromPoles

/-! Conditional A.7 for the true normalized Appendix C padded pair.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The padded deterministic anchors give the genuine conditional Gaussian
local law over all source heights and every time including zero. The reference
uses the actual compressed affine start and the original native cell convention. -/
theorem exists_eventually_gaussianFrom_dysonPaddedMixed_closedTimeLaw_of_nativeAnchors
    {δ β θ ε τ D q a l L B₁ B₂ Ux Uy c C : ℝ}
    (hδ : 0 < δ) (hβ : 0 ≤ β) (hβθ : β < θ) (hβε : β < ε) (hθ₁ : θ < 1)
    (hτ : 0 < τ) (hD : 0 ≤ D) (hq : 0 < q) (hq₁ : q < 1)
    (ha : 0 < a) (hl : 0 < l) (hL : 0 < L) (hUx : 0 ≤ Ux) (hUy : 0 ≤ Uy) (hc : 0 < c) (hC : 0 ≤ C) (k : ℕ) :
    let d := min (1/4 : ℝ) ((1-q)*a/4)
    ∃ W > 0,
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
    ∀ s : ℝ, 0 ≤ s → t₀ ≤ 1 → s ≤ M^(-τ)*t₀ →
      (gaussianFrom (diagonalEntries v) s).real {A |
        ∃ E ∈ Icc (q*ψ lo) (q*ψ hi), ∃ η ∈ Icc (M^(θ-1)) (M^k),
        W*M^ε/(M*η) < ‖traceResolvent A E η-
          freeSpectralMeasureStieltjes μ s ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤ M^(-D) := by
  intro d
  obtain ⟨U,P,V,hU,hP,hV,hPoles⟩ := exists_eventually_dysonPaddedMixed_referencePoles
    (B₁ := B₁) (B₂ := B₂) hδ hβ hq hq₁ ha hl hL hUx hUy hc hC
  obtain ⟨W,hW,hLaw⟩ := exists_eventually_gaussianFrom_interpolationClosedTimeLaw_of_poles
    hβ hβθ hβε hθ₁ hτ hL.le hU.le hV hP.le hD k
  have hNat : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  have hLaw' := hNat.eventually hLaw
  refine ⟨W,hW,?_⟩
  filter_upwards [hPoles,hLaw'] with n hPoles hLaw
  intro lo hi h hmid p hp₀ hp₁ iY hiY outer gap y X hXmono fX fY α G t₀ e hα hG hGδ ht₀ he hNative
    hCenter hRangeX hRangeY hLX hLY hRX hRY hUpX hLowX M b r Y ψ v μ ht₀r hRoot hSmall
    hMatchX hMatchY hYmono hUpY hMeas hCont hStrict hLip hDer s hs ht₀₁ hShort
  have hh := hPoles h hmid hp₀ hp₁ iY hiY outer gap y hXmono hα hG hGδ ht₀ he hNative hCenter
    hRangeX hRangeY hLX hLY hRX hRY hUpX hLowX ht₀r hRoot hSmall
    hMatchX hMatchY hYmono hUpY hMeas hCont hStrict hLip hDer
  have hlo : (lo:ℝ) ≤ (hi:ℝ) := by exact_mod_cast h.le
  have hWidth₀ : 0 < a*G := mul_pos ha hG
  have hStrip : ψ lo < ψ hi := by
    linarith only [hh.2.2.2.1, hh.2.2.2.2.1, hWidth₀]
  have hLeft : q*ψ lo < q*ψ hi := mul_lt_mul_of_pos_left hStrip hq
  have hG₁ : G ≤ 1 := hGδ.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (by omega : 1 ≤ n+1)) (neg_nonpos.mpr hδ.le))
  have hWidth : q*ψ hi-q*ψ lo ≤ 1 := by
    have hLo := (abs_le.mp (hh.2.2.1 lo ⟨le_rfl,hlo⟩)).1
    have hHi := (abs_le.mp (hh.2.2.1 hi ⟨hlo,le_rfl⟩)).2
    have hW : ψ hi-ψ lo ≤ G/2 := by linarith only [hLo,hHi]
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left hW hq.le).trans ?_
    exact (mul_le_of_le_one_left (by positivity) hq₁.le).trans (by linarith only [hG₁])
  have hM₁ : 1 ≤ M := Nat.one_le_cast.mpr (by omega : 1 ≤ 2*n+1)
  have hTime : s ≤ t₀ := hShort.trans
    (mul_le_of_le_one_left ht₀.le (Real.rpow_le_one_of_one_le_of_nonpos hM₁ (neg_nonpos.mpr hτ.le)))
  have hDiag (i j : Fin (2*n+1)) (hij : i ≠ j) :
      symmetricFill (diagonalEntries v) i j = 0 := by
    rw [symmetricFill_diagonalEntries,Matrix.diagonal_apply_ne _ hij]
  have hDg (i : Fin (2*n+1)) : symmetricFill (diagonalEntries v) i i = v i := by
    rw [symmetricFill_diagonalEntries,Matrix.diagonal_apply_eq]
  have hConditional := hLaw (diagonalEntries v) s t₀ (q*ψ lo) (q*ψ hi) p lo hi ψ
    hp₀ hp₁ h hMeas hDiag hLeft hWidth hs ht₀ ht₀₁ hShort hLip
    (fun i hi => by rw [hDg]; exact hh.2.1 i hi)
  rw [show (fun j => symmetricFill (diagonalEntries v) j j) = v from funext hDg] at hConditional
  exact hConditional fun E hE w hw hShift =>
    let hP := hh.2.2.2.2.2 E hE w hw (hShift.trans (Real.sqrt_le_sqrt hTime))
    ⟨hP.1,hP.2.1,hP.2.2.2⟩

end LevyProbe
