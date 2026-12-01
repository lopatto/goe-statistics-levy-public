module

public import Gaussian.ShiftFourierLocalization
public import Gaussian.ShiftFourierGaussianDerivative
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Weighted `L¹` bounds for the compact inverse multiplier in LSY v4, §7.1.4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff FourierTransform NNReal SchwartzMap ENat

namespace LevyProbe

private theorem tsupport_iteratedDeriv_subset_shift {f : ℝ → ℂ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih

private theorem hasCompactSupport_iteratedDeriv_shift {f : ℝ → ℂ} (h : HasCompactSupport f)
    (n : ℕ) : HasCompactSupport (iteratedDeriv n f) :=
  h.of_isClosed_subset isClosed_closure (tsupport_iteratedDeriv_subset_shift n)

private theorem pow_mul_one_add_sq_le (m : ℕ) (x : ℝ) :
    |x| ^ m * (1 + x ^ 2) ≤ 2 * (1 + |x| ^ (m + 2)) := by
  rw [← sq_abs x, mul_add, mul_one, ← pow_add]
  by_cases h : |x| ≤ 1
  · have hm := pow_le_one₀ (abs_nonneg x) h (n := m)
    linarith only [hm, show 0 ≤ |x| ^ (m + 2) by positivity]
  · have hm := pow_le_pow_right₀ (le_of_not_ge h) (show m ≤ m + 2 by omega)
    linarith only [hm]

/-- `universalityperturbation2`: the absolute moment of a compact inverse Fourier kernel
is bounded by the `L¹` size of the multiplier and its derivative of order `m + 2`. -/
theorem integral_abs_pow_mul_norm_fourierInv_le {f : ℝ → ℂ} (hCompact : HasCompactSupport f)
    (hSmooth : ContDiff ℝ ∞ f) (m : ℕ) :
    (∫ y : ℝ, |y| ^ m * ‖𝓕⁻ f y‖) ≤ 2 * Real.pi *
      ((∫ ξ, ‖f ξ‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ ξ, ‖iteratedDeriv (m + 2) f ξ‖) := by
  let n := m + 2
  let C := (∫ ξ, ‖f ξ‖) + ((2 * Real.pi) ^ n)⁻¹ * ∫ ξ, ‖iteratedDeriv n f ξ‖
  have hFInt (k : ℕ) : Integrable (iteratedDeriv k f) :=
    (hSmooth.continuous_iteratedDeriv k (mod_cast le_top)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv_shift hCompact k)
  have hC (y : ℝ) : (1 + |y| ^ n) * ‖𝓕⁻ f y‖ ≤ C := by
    have h := Real.one_add_pow_mul_norm_fourier_le (hSmooth.of_le (mod_cast le_top : (n : ℕ∞ω) ≤ ∞))
      (fun k _ => hFInt k) (-y)
    simpa only [abs_neg, ← Real.fourierInv_eq_fourier_neg] using h
  have hI : Integrable (fun y : ℝ => |y| ^ m * ‖𝓕⁻ f y‖) := by
    let S := hCompact.toSchwartzMap hSmooth
    have hS : ((𝓕⁻ S : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = 𝓕⁻ f := SchwartzMap.fourierInv_coe S
    rw [← hS]
    simpa only [Real.norm_eq_abs] using (𝓕⁻ S : 𝓢(ℝ, ℂ)).integrable_pow_mul volume m
  have hBound (y : ℝ) : |y| ^ m * ‖𝓕⁻ f y‖ ≤ (2 * C) * (1 + y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)).2
    calc
      _ = (|y| ^ m * (1 + y ^ 2)) * ‖𝓕⁻ f y‖ := by ring
      _ ≤ (2 * (1 + |y| ^ n)) * ‖𝓕⁻ f y‖ :=
        mul_le_mul_of_nonneg_right (pow_mul_one_add_sq_le m y) (norm_nonneg _)
      _ = 2 * ((1 + |y| ^ n) * ‖𝓕⁻ f y‖) := mul_assoc _ _ _
      _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hC y) (by norm_num)
  calc
    _ ≤ ∫ y, (2 * C) * (1 + y ^ 2)⁻¹ :=
      integral_mono hI (integrable_inv_one_add_sq.const_mul (2 * C)) hBound
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; unfold C n; ring

private theorem smooth_shiftInverseHeatMultiplier (v : ℝ≥0) {κ : ℝ → ℂ}
    (hSmooth : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (shiftInverseHeatMultiplier v κ) := by
  unfold shiftInverseHeatMultiplier shiftGaussianExponent
  apply hSmooth.mul
  exact Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => Real.exp (2 * Real.pi ^ 2 * v * x ^ 2)) by fun_prop)

private theorem tsupport_iteratedDeriv_shiftInverseHeatMultiplier_subset (v : ℝ≥0)
    (κ : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n (shiftInverseHeatMultiplier v κ)) ⊆ tsupport κ :=
  (tsupport_iteratedDeriv_subset_shift n).trans tsupport_mul_subset_left

private theorem exists_integral_norm_iteratedDeriv_shiftInverseHeatMultiplier_le {κ : ℝ → ℂ}
    (hSmooth : ContDiff ℝ ∞ κ) {S : ℝ} (hS : 0 ≤ S) (hBand : tsupport κ ⊆ Icc (-S) S) (n : ℕ) :
    ∃ C ≥ 0, ∀ v : ℝ≥0, let a := 2 * Real.pi ^ 2 * (v : ℝ)
      (∫ x, ‖iteratedDeriv n (shiftInverseHeatMultiplier v κ) x‖) ≤
        C * (1 + a) ^ n * Real.exp (a * S ^ 2) := by
  let I := Icc (-S) S
  have hComp : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset isClosed_closure hBand
  let K := hComp.toSchwartzMap hSmooth
  let M (i : Fin (n + 1)) := SchwartzMap.seminorm ℝ 0 i.val K
  have hM (i : Fin (n + 1)) (x : ℝ) : ‖iteratedDeriv i.val κ x‖ ≤ M i := by
    change ‖iteratedDeriv i.val (K : ℝ → ℂ) x‖ ≤ _
    simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm' ℝ 0 i.val K x
  have hMnonneg (i : Fin (n + 1)) : 0 ≤ M i := (norm_nonneg _).trans (hM i 0)
  choose C hC hBound using fun i : Fin (n + 1) =>
    exists_norm_iteratedDeriv_complex_exp_sq_le S hS (n - i.val)
  let D (i : Fin (n + 1)) := (n.choose i.val : ℝ) * M i * C i
  let Dsum := ∑ i, D i
  have hDsum : 0 ≤ Dsum := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (hMnonneg i)) (hC i)
  let V := (volume : Measure ℝ).real I
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨V * Dsum, mul_nonneg hV hDsum, ?_⟩
  intro v a
  let e (x : ℝ) : ℂ := ↑(Real.exp (a * x ^ 2))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : ContDiff ℝ n e := Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ n (fun x : ℝ => Real.exp (a * x ^ 2)) by fun_prop)
  have hI : ∀ x ∈ I, |x| ≤ S := fun _ hx => abs_le.mpr hx
  have hSum (x : ℝ) (hx : x ∈ I) :
      ‖iteratedDeriv n (shiftInverseHeatMultiplier v κ) x‖ ≤
        Dsum * ((1 + a) ^ n * Real.exp (a * S ^ 2)) := by
    change ‖iteratedDeriv n (κ * e) x‖ ≤ _
    rw [iteratedDeriv_mul (hSmooth.of_le (mod_cast le_top)).contDiffAt he.contDiffAt,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        (n.choose i : ℂ) * iteratedDeriv i κ x * iteratedDeriv (n - i) e x) (n + 1)]
    refine (norm_sum_le _ _).trans ?_
    unfold Dsum
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hPower : (1 + a) ^ (n - i.val) ≤ (1 + a) ^ n :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
    have hE : ‖iteratedDeriv (n - i.val) e x‖ ≤ C i * (1 + a) ^ n * Real.exp (a * S ^ 2) :=
      (hBound i a ha x (hI x hx)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (hC i)) (Real.exp_nonneg _))
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ ((n.choose i.val : ℝ) * M i) * (C i * (1 + a) ^ n * Real.exp (a * S ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hM i x) (by positivity)) hE (norm_nonneg _)
          (mul_nonneg (by positivity) (hMnonneg i))
      _ = _ := by unfold D; ring
  have hMComp : HasCompactSupport (shiftInverseHeatMultiplier v κ) := hComp.mul_right
  let f (x : ℝ) := ‖iteratedDeriv n (shiftInverseHeatMultiplier v κ) x‖
  have hf : Integrable f := ((smooth_shiftInverseHeatMultiplier v hSmooth).continuous_iteratedDeriv
    n (mod_cast le_top)).norm.integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv_shift hMComp n).norm
  have hOut : (∫ x in Iᶜ, f x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hNot : x ∉ tsupport (iteratedDeriv n (shiftInverseHeatMultiplier v κ)) :=
      fun h => hx (hBand (tsupport_iteratedDeriv_shiftInverseHeatMultiplier_subset v κ n h))
    have hZero : iteratedDeriv n (shiftInverseHeatMultiplier v κ) x = 0 :=
      image_eq_zero_of_notMem_tsupport hNot
    simp only [f, hZero, norm_zero]
  have hIntConst : IntegrableOn (fun _ => Dsum * ((1 + a) ^ n * Real.exp (a * S ^ 2))) I :=
    integrableOn_const (isCompact_Icc : IsCompact I).measure_lt_top.ne
  change (∫ x, f x) ≤ _
  rw [← integral_add_compl (show MeasurableSet I from measurableSet_Icc) hf, hOut, add_zero]
  calc
    _ ≤ ∫ _ in I, Dsum * ((1 + a) ^ n * Real.exp (a * S ^ 2)) :=
      setIntegral_mono_on hf.integrableOn hIntConst measurableSet_Icc hSum
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; unfold V; ring

/-- `universalityperturbation2`: the `m`-th absolute moment of the inverse Gaussian kernel
loses only an `m + 2`-degree factor in the variance and the exponential on the cutoff band. -/
theorem exists_integral_abs_pow_mul_shiftInverseHeatKernel_le {κ : ℝ → ℂ}
    (hSmooth : ContDiff ℝ ∞ κ) {S : ℝ} (hS : 0 ≤ S) (hBand : tsupport κ ⊆ Icc (-S) S)
    (m : ℕ) : ∃ C ≥ 0, ∀ v : ℝ≥0, let a := 2 * Real.pi ^ 2 * (v : ℝ)
      (∫ y, |y| ^ m * ‖shiftInverseHeatKernel v κ y‖) ≤
        C * (1 + a) ^ (m + 2) * Real.exp (a * S ^ 2) := by
  let n := m + 2
  let c := ((2 * Real.pi) ^ n)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hComp : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset isClosed_closure hBand
  obtain ⟨C₀, hC₀, h₀⟩ := exists_integral_norm_iteratedDeriv_shiftInverseHeatMultiplier_le
    hSmooth hS hBand 0
  obtain ⟨Cₙ, hCₙ, hₙ⟩ := exists_integral_norm_iteratedDeriv_shiftInverseHeatMultiplier_le
    hSmooth hS hBand n
  refine ⟨2 * Real.pi * (C₀ + c * Cₙ), by positivity, ?_⟩
  intro v a
  let f := shiftInverseHeatMultiplier v κ
  have hFComp : HasCompactSupport f := hComp.mul_right
  have h0 : (∫ ξ, ‖f ξ‖) ≤ C₀ * Real.exp (a * S ^ 2) := by
    simpa only [f, iteratedDeriv_zero, id_eq, pow_zero, mul_one] using h₀ v
  have hN : (∫ ξ, ‖iteratedDeriv n f ξ‖) ≤ Cₙ * (1 + a) ^ n * Real.exp (a * S ^ 2) := hₙ v
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hPower : 1 ≤ (1 + a) ^ n := one_le_pow₀ (by linarith)
  have h0' : (∫ ξ, ‖f ξ‖) ≤ C₀ * (1 + a) ^ n * Real.exp (a * S ^ 2) := by
    apply h0.trans
    have hGrowth := mul_le_mul_of_nonneg_left hPower hC₀
    simpa only [mul_one] using (mul_le_mul_of_nonneg_right hGrowth (Real.exp_nonneg (a * S ^ 2)))
  refine (integral_abs_pow_mul_norm_fourierInv_le hFComp (smooth_shiftInverseHeatMultiplier v hSmooth) m).trans ?_
  change 2 * Real.pi * ((∫ ξ, ‖f ξ‖) + c * ∫ ξ, ‖iteratedDeriv n f ξ‖) ≤ _
  calc
    _ ≤ 2 * Real.pi * (C₀ * (1 + a) ^ n * Real.exp (a * S ^ 2) +
        c * (Cₙ * (1 + a) ^ n * Real.exp (a * S ^ 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add h0' (mul_le_mul_of_nonneg_left hN hc)) (by positivity)
    _ = _ := by
      change _ = 2 * Real.pi * (C₀ + c * Cₙ) * (1 + a) ^ n * Real.exp (a * S ^ 2)
      ring

end LevyProbe
