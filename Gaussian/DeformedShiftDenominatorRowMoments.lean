module

public import Gaussian.DeformedShiftNativeDensity
public import Gaussian.DeformedShiftResponseWard
import Gaussian.ShiftExpectationBounds

/-! Conditional Gaussian denominator row moments on the native local-law event. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace LevyProbe

/-- Every fixed positive integer moment of the exactly centered Gaussian
Schur row has the Ward scale on the local-law event. The global scale
on its complement is explicit, for either spectral half-plane. -/
theorem integral_norm_pow_gaussianSchurFluctuation_le_of_nativeMinor
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) {k : ℕ} (hk : 0 < k)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hLocal : ∀ w ∈ G, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
    Integrable (fun w => ‖Q w‖^k) μ ∧
      (∫ w, ‖Q w‖^k ∂μ) ≤
        2*Real.exp 1*(k.factorial : ℝ)*(200000*(t/(n : ℝ)))^k *
        ((Real.sqrt ((n : ℝ)*(M+K/((n : ℝ)*a))/a))^k+
          (Real.sqrt ((n : ℝ)/a^2))^k*μ.real Gᶜ) := by
  intro μ a Q
  let R (w : UpperEntries n) := minorResolvent w i z.re z.im
  let J := {j : Fin n // j ≠ i}
  let X (w : UpperEntries n) := (Real.sqrt (squaredFrobenius (R w)))^k
  let L := Real.sqrt ((n : ℝ)*(M+K/((n : ℝ)*a))/a)
  let H := Real.sqrt ((n : ℝ)/a^2)
  let _ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← map_gaussianFromStandardUpper]
    infer_instance
  have ha : 0 < a := abs_pos.mpr hz
  have hR (j l : J) : Measurable (fun w => R w j l) := measurable_minorResolvent_apply i j l z.re hz
  have hX : Measurable X := by
    apply Measurable.pow_const
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun l _ => (hR j l).norm.pow_const 2
  have hX₀ (w : UpperEntries n) : 0 ≤ X w := by unfold X; positivity
  have hPoint (w : UpperEntries n) : X w =
      (Real.sqrt ((n : ℝ)*|(normalizedMinorResolventTrace w i z.re z.im).im|/a))^k := by
    simp only [X,R,a,squaredFrobenius_minorResolvent_eq_abs_im_normalizedTrace w i z.re hz]
  have hL (w : UpperEntries n) (hw : w ∈ G) : X w ≤ L^k := by
    let m := normalizedMinorResolventTrace w i z.re z.im
    let F := deformedFreeStieltjesComplex u t z
    have hM' : |m.im| ≤ M+K/((n : ℝ)*a) := by
      calc
        |m.im| = |F.im+(m-F).im| := by rw [Complex.sub_im]; congr 1; ring
        _ ≤ |F.im|+|(m-F).im| := abs_add_le _ _
        _ ≤ _ := add_le_add hFree ((Complex.abs_im_le_norm _).trans (hLocal w hw))
    rw [hPoint]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg _)) ha.le)) _
  have hH (w : UpperEntries n) : X w ≤ H^k := by
    have h := (Complex.abs_im_le_norm (normalizedMinorResolventTrace w i z.re z.im)).trans
      (norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
    rw [hPoint]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) _
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) ha.le).trans_eq ?_
    change (n : ℝ)*a⁻¹/a = (n : ℝ)/a^2
    ring
  have hXi : Integrable X μ := (integrable_const (H^k)).mono' hX.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hX₀ w)]; exact hH w)
  have hCap := integral_le_of_nonneg_of_good_event (μ := μ) hX hX₀ hG (by unfold L; positivity) hL hH
  have hRaw : Integrable (fun w => (Real.sqrt (∑ j, ∑ l, ‖R (zeroSites w {i}) j l‖^2))^k) μ := by
    simpa only [R,minorResolvent_zeroSites_singleton,X,squaredFrobenius] using hXi
  have hQ (w : UpperEntries n) : realRowQuadraticForm (R (zeroSites w {i})) (fun j => symmetricFill w i j)-
      ((t/(n : ℝ) : ℝ) : ℂ)*(R (zeroSites w {i})).trace = Q w := by
    simp only [Q,R,minorResolvent_zeroSites_singleton,gaussianSchurFluctuation,excludedSchurCoefficient_empty _ _ _ _ hz]
  have h := integrable_norm_pow_gaussianMinorRowCentered_and_integral_le u hu i ht R hR hk hRaw
  dsimp only at h
  simp only [hQ] at h
  simp only [R,minorResolvent_zeroSites_singleton] at h
  refine ⟨h.1,h.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hCap

end LevyProbe
