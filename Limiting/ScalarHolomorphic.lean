module

public import Limiting.BoundarySector
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The physical scalar fixed point and Stieltjes transform are holomorphic. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Set
open scoped Real Topology

namespace LevyProbe

/-- The derivative of the fractional moment in the second argument. -/
def phiDerivativeW (α : ℝ) (z w : ℂ) : ℂ :=
  -(Real.Gamma (1 - α / 2) : ℂ) *
    laplaceMoment (α / 2) (α / 2 - 1 + α / 2) z w / (Real.Gamma (α / 2) : ℂ)

theorem continuousOn_phiDerivativeW {α b : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hb : 0 < b) :
    ContinuousOn (fun v : ℂ × ℂ => phiDerivativeW α v.1 v.2)
      {v | 0 ≤ v.1.im ∧ b ≤ v.2.re} := by
  unfold phiDerivativeW
  exact (continuousOn_const.mul (continuousOn_laplaceMoment (by linarith) (by linarith)
    (by linarith) le_rfl hb.le (.inr hb))).div_const _

private theorem phi_ne_id_at_some_interior {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z : ℂ} (hz : 0 ≤ z.im) : ∃ w, sectorInterior (α / 2) w ∧ phi α z w ≠ w := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  obtain ⟨C, hC, hBound⟩ := norm_integral_stableDenominator_inversePower_le hp hp₁
  let W : ℂ := ((C + 1 : ℝ) : ℂ)
  have hRpos : 0 < C + 1 := by linarith
  have hW : sectorInterior (α / 2) W := by
    refine ⟨hRpos, ?_⟩
    change |(((C + 1 : ℝ) : ℂ)).arg| < _
    rw [Complex.arg_ofReal_of_nonneg hRpos.le, abs_zero]
    positivity
  have hW₀ : W ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
  have hClosed := sectorInterior_sector hp.le hp₁.le hW
  have heq : phi α z W =
      ∫ l, stableDenominator (α / 2) z W l ^ ((-(α / 2) : ℝ) : ℂ)
        ∂positiveStableMeasure (α / 2) := by
    rcases hz.eq_or_lt with h | h
    · have hZ : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
      rw [hZ]
      exact phi_eq_integral_stableDenominator_real hα hα₂ hClosed hW₀
    · exact phi_eq_integral_stableDenominator hα hα₂ h hClosed
  refine ⟨W, hW, fun hEq => ?_⟩
  have h := hBound z W hW₀
  rw [← heq, hEq] at h
  change ‖((C + 1 : ℝ) : ℂ)‖ ≤ C / ‖((C + 1 : ℝ) : ℂ)‖ at h
  rw [Complex.norm_of_nonneg hRpos.le] at h
  linarith [h.trans (div_le_self hC.le (by linarith : 1 ≤ C + 1))]

/-- The scalar fixed-point residual has a nonzero derivative in its second argument. -/
theorem phiDerivativeW_ne_one {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {z w : ℂ} (hz : 0 ≤ z.im) (hw : sectorInterior (α / 2) w) (hf : phi α z w = w) :
    phiDerivativeW α z w ≠ 1 := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  have hmap : MapsTo (phi α z) {u | sectorInterior (α / 2) u} {u | sectorInterior (α / 2) u} := by
    intro u hu
    rcases hz.eq_or_lt with h | h
    · have hZ : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
      rw [hZ]
      exact sectorInterior_phi_of_real hα hα₂ hu
    · exact sectorInterior_phi hα hα₂ h (sectorInterior_sector hp.le hp₁.le hu)
  have h := sectorInterior_fixedPoint_deriv_ne_one hp hp₁ hmap
    (fun _ hu => (hasDerivAt_phi_of_nonneg hα hα₂ hz hu.1).differentiableAt)
    (phi_ne_id_at_some_interior hα hα₂ hz) hw hf
  have hDeriv : deriv (phi α z) w = phiDerivativeW α z w :=
    (hasDerivAt_phi_of_nonneg hα hα₂ hz hw.1).deriv
  rwa [hDeriv] at h

private theorem joint_moment_strictDerivative {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : -1 < r) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.re) :
    HasStrictFDerivAt (fun v : ℂ × ℂ => laplaceMoment p r v.1 v.2)
      ((toSpanSingleton ℂ (Complex.I * laplaceMoment p (r + 1) z w)).coprod
        (toSpanSingleton ℂ (-(Real.Gamma (1 - p) : ℂ) * laplaceMoment p (r + p) z w)))
      (z, w) := by
  let a := z.im / 2
  let b := w.re / 2
  have ha : 0 < a := half_pos hz
  have hb : 0 < b := half_pos hw
  let S : Set (ℂ × ℂ) := {v | a ≤ v.1.im ∧ b ≤ v.2.re}
  have hS : S ∈ 𝓝 (z, w) := by
    have hOpen : IsOpen ({v : ℂ × ℂ | a < v.1.im ∧ b < v.2.re}) :=
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
    have hMem : (z, w) ∈ {v : ℂ × ℂ | a < v.1.im ∧ b < v.2.re} :=
      ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    exact mem_of_superset (hOpen.mem_nhds hMem) (fun _ hv => ⟨hv.1.le, hv.2.le⟩)
  have hzW : (z, w) ∈ S := mem_of_mem_nhds hS
  let A (u v : ℂ) := toSpanSingleton ℂ (Complex.I * laplaceMoment p (r + 1) u v)
  let B (u v : ℂ) := toSpanSingleton ℂ (-(Real.Gamma (1 - p) : ℂ) * laplaceMoment p (r + p) u v)
  have hA : ContinuousAt (fun v : ℂ × ℂ => A v.1 v.2) (z, w) := by
    have hCont : ContinuousOn (fun v : ℂ × ℂ => Complex.I * laplaceMoment p (r + 1) v.1 v.2) S :=
      continuousOn_const.mul (continuousOn_laplaceMoment hp hp₁ (by linarith) ha.le hb.le (.inl ha))
    exact (toSpanSingletonLIE ℂ ℂ).continuous.continuousAt.comp ((hCont _ hzW).continuousAt hS)
  have hB : ContinuousAt (fun v : ℂ × ℂ => B v.1 v.2) (z, w) := by
    have hCont : ContinuousOn (fun v : ℂ × ℂ =>
        -(Real.Gamma (1 - p) : ℂ) * laplaceMoment p (r + p) v.1 v.2) S :=
      continuousOn_const.mul (continuousOn_laplaceMoment hp hp₁ (by linarith) ha.le hb.le (.inl ha))
    exact (toSpanSingletonLIE ℂ ℂ).continuous.continuousAt.comp ((hCont _ hzW).continuousAt hS)
  have hDa : ∀ᶠ v : ℂ × ℂ in 𝓝 (z, w),
      HasFDerivAt (fun u => laplaceMoment p r u v.2) (A v.1 v.2) v.1 := by
    filter_upwards [hS] with v hv
    exact (hasDerivAt_laplaceMoment_z hp hp₁ hr (ha.trans_le hv.1) (hb.le.trans hv.2)).hasFDerivAt
  have hDb : ∀ᶠ v : ℂ × ℂ in 𝓝 (z, w),
      HasFDerivAt (fun u => laplaceMoment p r v.1 u) (B v.1 v.2) v.2 := by
    filter_upwards [hS] with v hv
    exact (hasDerivAt_laplaceMoment_w_of_nonneg hp hp₁ hr (ha.le.trans hv.1)
      (hb.trans_le hv.2)).hasFDerivAt
  exact hasStrictFDerivAt_uncurry_coprod (u := (z, w)) (f := fun u v => laplaceMoment p r u v)
    (f₁ := A) (f₂ := B) hDa hDb hA hB

private theorem isInvertible_toSpanSingleton {d : ℂ} (hd : d ≠ 0) :
    (toSpanSingleton ℂ d).IsInvertible := by
  let e := (LinearEquiv.smulOfNeZero ℂ ℂ d hd).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  change d * u = u * d
  ring

/-- `psi`: the physical fixed point depends holomorphically on the spectral parameter. -/
theorem differentiableAt_fixedPoint {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {z : ℂ}
    (hz : 0 < z.im) : DifferentiableAt ℂ (fixedPoint α) z := by
  let p := α / 2
  let w := fixedPoint α z
  let c : ℂ := Real.Gamma p
  let f (v : ℂ × ℂ) := phi α v.1 v.2 - v.2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hwC : sector p w := (fixedPoint_spec hα hα₂ hz).1
  have hwEq : phi α z w = w := (fixedPoint_spec hα hα₂ hz).2
  have hw : sectorInterior p w := hwEq ▸ sectorInterior_phi hα hα₂ hz hwC
  have hzF : f (z, w) = 0 := sub_eq_zero.mpr hwEq
  let A := toSpanSingleton ℂ (Complex.I * laplaceMoment p (p - 1 + 1) z w)
  let B := toSpanSingleton ℂ (-(Real.Gamma (1 - p) : ℂ) * laplaceMoment p (p - 1 + p) z w)
  let D := c⁻¹ • A.coprod B - ContinuousLinearMap.snd ℂ ℂ ℂ
  have hd : HasStrictFDerivAt f D (z, w) := by
    have h := ((joint_moment_strictDerivative (p := p) (r := p - 1) hp hp₁
      (by linarith) hz hw.1).const_smul c⁻¹).sub hasStrictFDerivAt_snd
    have hEq : f = (c⁻¹ • fun v : ℂ × ℂ => laplaceMoment p (p - 1) v.1 v.2) - Prod.snd := by
      funext v
      change laplaceMoment p (p - 1) v.1 v.2 / c - v.2 =
        c⁻¹ * laplaceMoment p (p - 1) v.1 v.2 - v.2
      rw [div_eq_inv_mul]
    rw [hEq]
    exact h
  have hD2 : D.comp (ContinuousLinearMap.inr ℂ ℂ ℂ) = toSpanSingleton ℂ (phiDerivativeW α z w - 1) := by
    ext
    simp [D, phiDerivativeW, B, c, p, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, div_eq_inv_mul]
  have hinv : (D.comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).IsInvertible := by
    rw [hD2]
    exact isInvertible_toSpanSingleton (sub_ne_zero.mpr (phiDerivativeW_ne_one hα hα₂ hz.le hw hwEq))
  let Y := hd.implicitFunctionOfProdDomain hinv
  have hY : DifferentiableAt ℂ Y z :=
    (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.differentiableAt
  have hyFix : ∀ᶠ u in 𝓝 z, f (u, Y u) = f (z, w) :=
    hd.eventually_apply_implicitFunctionOfProdDomain hinv
  have hyTend : Tendsto Y (𝓝 z) (𝓝 w) := hd.tendsto_implicitFunctionOfProdDomain hinv
  have hySec : ∀ᶠ u in 𝓝 z, sectorInterior p (Y u) :=
    hyTend.eventually ((isOpen_sectorInterior hp hp₁).mem_nhds hw)
  have hUpper : ∀ᶠ u : ℂ in 𝓝 z, 0 < u.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  apply hY.congr_of_eventuallyEq
  filter_upwards [hyFix, hySec, hUpper] with u hu huS huI
  have huFix : phi α u (Y u) = Y u := sub_eq_zero.mp (hu.trans hzF)
  exact phi_sector_fixedPoint_unique hα hα₂ huI (fixedPoint_spec hα hα₂ huI).1
    (sectorInterior_sector hp.le hp₁.le huS) (fixedPoint_spec hα hα₂ huI).2 huFix

/-- `stieltjespsi`: the physical Stieltjes transform is holomorphic in the upper half-plane. -/
theorem differentiableAt_stieltjes {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {z : ℂ}
    (hz : 0 < z.im) : DifferentiableAt ℂ (stieltjes α) z := by
  have hw := (fixedPoint_spec hα hα₂ hz).2 ▸
    sectorInterior_phi hα hα₂ hz (fixedPoint_spec hα hα₂ hz).1
  have hJ := (joint_moment_strictDerivative (p := α / 2) (r := 0)
    (by linarith) (by linarith) (by norm_num) hz hw.1).hasFDerivAt.differentiableAt
  have hd : DifferentiableAt ℂ (fun u => (u, fixedPoint α u)) z :=
    differentiableAt_id.prodMk (differentiableAt_fixedPoint hα hα₂ hz)
  have hM : DifferentiableAt ℂ (fun u => laplaceMoment (α / 2) 0 u (fixedPoint α u)) z :=
    DifferentiableAt.comp (f := fun u => (u, fixedPoint α u))
      (g := fun v : ℂ × ℂ => laplaceMoment (α / 2) 0 v.1 v.2) z hJ hd
  unfold stieltjes
  simp only [psi_eq_laplaceMoment]
  exact (differentiableAt_const Complex.I).mul hM

end LevyProbe
