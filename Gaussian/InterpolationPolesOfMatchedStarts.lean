module

public import Gaussian.InterpolationMixedBroadAnchors
public import Gaussian.InterpolationActualInitialPoleBounds

/-! The exact interpolated starting spectrum inherits all local initial pole estimates. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace LevyProbe

/-- Interchanging the two endpoints corresponds to reflecting the label. -/
theorem affineSpectralPosition_swap {X : Type*} (f g : X → ℝ) (a : ℝ) :
    affineSpectralPosition f (fun x => g x-f x) (1-a) =
      affineSpectralPosition g (fun x => f x-g x) a := by
  funext x
  unfold affineSpectralPosition
  ring

/-- Exact initial rank matching, broad marginal poles and a smooth affine
chart give the uniform pole estimates of the mixed starting distribution. -/
theorem interpolationReference_poles_of_matched_starts
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {i₀ : Fin n} (hi₀ : i₀ ∈ Icc lo hi) {a b m R G H C Ux Uy c : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b) (hG : 0 < G)
    (hbm : b ≤ m) (hR : R+b ≤ G) (hUx : 0 ≤ Ux) (hUy : 0 ≤ Uy)
    (hc : 0 < c) (hC : 0 ≤ C)
    {f₀ f₁ : ℝ → ℝ} {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (hCenter : f₀ i₀ = 0) (hMatch₀ : ∀ i ∈ Icc lo hi, |x i-f₀ i| ≤ b)
    (hMatch₁ : ∀ i ∈ Icc lo hi, |y i-f₁ i| ≤ b)
    (hRange₀ : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f₀ u| ≤ R)
    (hRange₁ : ∀ u ∈ Icc (lo : ℝ) (hi : ℝ), |f₁ u| ≤ R)
    (hLeft₀ : f₀ lo ≤ -m) (hLeft₁ : f₁ lo ≤ -m)
    (hRight₀ : m ≤ f₀ hi) (hRight₁ : m ≤ f₁ hi)
    (hEnv : ∀ i, |y i| ≤ C*(|(i : ℝ)-(i₀ : ℝ)|/(n : ℝ)+b))
    (hX : ∀ η ≥ G, (stieltjesVector x ⟨0,η⟩).im ≤ Ux)
    (hY : ∀ η ≥ G, (stieltjesVector y ⟨0,η⟩).im ≤ Uy)
    (hFloor : ∀ η ∈ Icc G H, c ≤ (stieltjesVector x ⟨0,η⟩).im)
    {t₀ r q e l L B₁ B₂ : ℝ} (ht₀ : 0 < t₀) (htr : t₀ ≤ r) (hrG : r ≤ G)
    (hl : 0 < l) (hL : 0 < L) (hq : q ≤ 1) (hSmall : b+L/(n : ℝ) ≤ G/4)
    (hMargin : b+e+r < (1-q)*m) :
    let ψ := affineSpectralPosition f₀ (fun z => f₁ z-f₀ z) a
    let d := affineSpectralPosition x (fun i => y i-x i) a
    let μ := interpolationReferenceMeasure p lo hi ψ d
    let U := 8*(Ux+Uy)
    let Q := max 1 (4*Ux/c)
    let J := max Q (C*(2*Q*Ux+1))
    let V := (c/(2*(J^2+1)))/2
    let A := max 0 (max (1/l) (max (B₁/l^3) ((3*B₁^2+L*B₂)/l^5)))
    let U₀ := (1/l)*Real.pi+2*((3*G/r)*U)
    Measurable ψ → ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)) → StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)) →
    (∀ u ∈ Icc (lo : ℝ) (hi : ℝ), ∀ v ∈ Icc (lo : ℝ) (hi : ℝ),
      |ψ u-ψ v| ≤ (L/(n : ℝ))*|u-v|) →
    (∀ u ∈ Ioo (lo : ℝ) (hi : ℝ), DifferentiableAt ℝ ψ u ∧
      DifferentiableAt ℝ (deriv ψ) u ∧ DifferentiableAt ℝ (deriv (deriv ψ)) u ∧
      deriv ψ u ∈ Icc (l/(n : ℝ)) (L/(n : ℝ)) ∧
      |deriv (deriv ψ) u| ≤ B₁/((n : ℝ)^2*t₀) ∧
      |deriv (deriv (deriv ψ)) u| ≤ B₂/((n : ℝ)^3*t₀^2)) →
    ∀ E ∈ Icc (q*ψ lo) (q*ψ hi), ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ e →
      (spectralMeasureStieltjes μ w).im ≤ U₀ ∧
      ‖∫ y, (spectralCauchyKernel w y)^2 ∂μ‖ ≤ (A*(Real.pi+6)+2*U₀)/t₀ ∧
      (∀ y ∈ Ioc (0 : ℝ) r, (2/L)*y ≤ μ.real (Icc (w.re-y) (w.re+y))) ∧
      (w.im ≤ H → min ((2/L)*r/(2*G)) (V/3) ≤ (spectralMeasureStieltjes μ w).im) := by
  intro ψ d μ U Q J V A U₀ hMeas hCont hStrict hLip hD E hE w hw hShift
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₀.isLt)
  have hR₀ : R ≤ G := hR.trans' (le_add_of_nonneg_right hb)
  have hGeo := affineInterpolation_initialGeometry h.le ha₀ ha₁ hx hy hMatch₀ hMatch₁
    hRange₀ hRange₁ hLeft₀ hLeft₁ hRight₀ hRight₁
  have hlo : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
  have hLeft : -G ≤ ψ lo := by
    have h := abs_le.mp (hGeo.2.2.1 lo (left_mem_Icc.2 hlo))
    linarith only [h.1,hR₀]
  have hRight : ψ hi ≤ G := (abs_le.mp (hGeo.2.2.1 hi (right_mem_Icc.2 hlo))).2.trans hR₀
  have hAnchor := interpolationReference_broadAnchors_of_rank_matching hp₀ hp₁ h hi₀ ha₀ ha₁ hb hG
    (by linarith only [hSmall,show 0 ≤ L/(n : ℝ) by positivity,hG])
    (div_nonneg hL.le hN.le) hSmall hbm hR hUx hc hC hx hy hCenter hMatch₀ hMatch₁
    hRange₀ hRange₁ hLeft₀ hLeft₁ hRight₀ hRight₁ hMeas hLip hEnv hX hY hFloor
  have hV : 0 < V := by unfold V; positivity
  have hUp : 0 ≤ U := by unfold U; positivity
  have hPoles := interpolationReference_initial_pole_bounds hp₀ hp₁ h hMeas d hCont hStrict
    ht₀ htr hrG hl hL hUp hV hq hb hMargin hGeo.2.2.2.1 hGeo.2.2.2.2.1 hLeft hRight
    hGeo.2.2.2.2.2.1 hGeo.2.2.2.2.2.2 hLip hD hAnchor.1 E hE w hw hShift
  exact ⟨hPoles.1,hPoles.2.1,hPoles.2.2.1,fun hW => hPoles.2.2.2 H hW hAnchor.2⟩

end LevyProbe
