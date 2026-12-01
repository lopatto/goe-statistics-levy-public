module

public import Gaussian.ShiftMesoscopicProfile
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The derivative and support assumptions on the mesoscopic cutoff primitive in LSY v4, §6. -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped ContDiff

namespace LevyProbe

theorem deriv_cutoffShiftPrimitive_eq {χ p : ℝ → ℝ} (hχ : Continuous χ) (hp : Continuous p) :
    deriv (cutoffShiftPrimitive χ p) = fun x => χ x * p x :=
  funext fun x => (hasDerivAt_cutoffShiftPrimitive hχ hp x).deriv

/-- The continuous first derivative of the heat profile and cutoff make the primitive \(C^2\). -/
theorem contDiff_two_cutoffShiftPrimitive {χ p : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hp : ContDiff ℝ 1 p) : ContDiff ℝ 2 (cutoffShiftPrimitive χ p) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_cutoffShiftPrimitive hχ.continuous hp.continuous x).differentiableAt,
    fun h => ?_, ?_⟩
  · exact (by simpa using h : False).elim
  · rw [deriv_cutoffShiftPrimitive_eq hχ.continuous hp.continuous]
    exact hχ.mul hp

theorem deriv_deriv_cutoffShiftPrimitive_eq {χ p : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hp : ContDiff ℝ 1 p) (x : ℝ) :
    deriv (deriv (cutoffShiftPrimitive χ p)) x = deriv χ x * p x + χ x * deriv p x := by
  rw [deriv_cutoffShiftPrimitive_eq hχ.continuous hp.continuous]
  exact (((hχ.differentiable (by norm_num) x).hasDerivAt).mul
    ((hp.differentiable (by norm_num) x).hasDerivAt)).deriv

/-- The derivative cutoff stays in the prescribed mesoscopic spatial window. -/
theorem tsupport_deriv_cutoffShiftPrimitive_subset {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) : tsupport (deriv (cutoffShiftPrimitive χ p)) ⊆ tsupport χ := by
  rw [deriv_cutoffShiftPrimitive_eq hχ hp]
  exact tsupport_mul_subset_left

theorem tsupport_deriv_deriv_cutoffShiftPrimitive_subset {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) : tsupport (deriv (deriv (cutoffShiftPrimitive χ p))) ⊆ tsupport χ :=
  tsupport_deriv_subset.trans (tsupport_deriv_cutoffShiftPrimitive_subset hχ hp)

private theorem abs_cutoff_mul_le_profile {χ p : ℝ → ℝ} (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hp₀ : ∀ x, 0 ≤ p x) (x : ℝ) : |χ x * p x| ≤ p x := by
  rw [abs_of_nonneg (mul_nonneg (hχRange x).1 (hp₀ x))]
  exact mul_le_of_le_one_left (hp₀ x) (hχRange x).2

/-- The nonnegative cutoff profile bounds the first derivative pointwise and in \(L^1\). -/
theorem abs_deriv_cutoffShiftPrimitive_le {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x) (x : ℝ) :
    |deriv (cutoffShiftPrimitive χ p) x| ≤ p x := by
  rw [deriv_cutoffShiftPrimitive_eq hχ hp]
  exact abs_cutoff_mul_le_profile hχRange hp₀ x

theorem integral_abs_deriv_cutoffShiftPrimitive_le {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hpC : Continuous p) (hp : Integrable p) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hp₀ : ∀ x, 0 ≤ p x) :
    Integrable (deriv (cutoffShiftPrimitive χ p)) ∧
      (∫ x, |deriv (cutoffShiftPrimitive χ p) x|) ≤ ∫ x, p x := by
  have hI : Integrable (deriv (cutoffShiftPrimitive χ p)) := by
    rw [deriv_cutoffShiftPrimitive_eq hχ hpC]
    exact integrable_mul_cutoffShiftProfile hχ.measurable hp hχRange
  exact ⟨hI, integral_mono hI.abs hp (abs_deriv_cutoffShiftPrimitive_le hχ hpC hχRange hp₀)⟩

/-- The \(L^\infty\) second derivative estimate retains the two source factors from the
product rule. In the mesoscopic application the cutoff slope and profile each cost \(t^{-1}\). -/
theorem abs_deriv_deriv_cutoffShiftPrimitive_le {χ p : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hp : ContDiff ℝ 1 p) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {H : ℝ} (hχBound : ∀ x, |deriv χ x| ≤ H) (x : ℝ) :
    |deriv (deriv (cutoffShiftPrimitive χ p)) x| ≤ H * p x + |deriv p x| := by
  rw [deriv_deriv_cutoffShiftPrimitive_eq hχ hp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (hp₀ x)]
    exact mul_le_mul_of_nonneg_right (hχBound x) (hp₀ x)
  · rw [abs_mul, abs_of_nonneg (hχRange x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχRange x).2

/-- universalityperturbation2: the \(L^1\) second derivative estimate only needs control
of the profile's derivative on the cutoff support. -/
theorem integral_abs_deriv_deriv_cutoffShiftPrimitive_le {χ p : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχComp : HasCompactSupport χ) (hpC : ContDiff ℝ 1 p) (hp : Integrable p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {H : ℝ} (hχBound : ∀ x, |deriv χ x| ≤ H) :
    Integrable (deriv (deriv (cutoffShiftPrimitive χ p))) ∧
      (∫ x, |deriv (deriv (cutoffShiftPrimitive χ p)) x|) ≤
        H * (∫ x, p x) + ∫ x in tsupport χ, |deriv p x| := by
  let d := deriv (deriv (cutoffShiftPrimitive χ p))
  let A := tsupport χ
  have hDcont : Continuous d :=
    ((contDiff_two_cutoffShiftPrimitive hχ hpC).deriv' (n := 1)).continuous_deriv_one
  have hSub : tsupport d ⊆ A := tsupport_deriv_deriv_cutoffShiftPrimitive_subset hχ.continuous hpC.continuous
  have hComp : HasCompactSupport d := hχComp.of_isClosed_subset isClosed_closure hSub
  have hI : Integrable d := hDcont.integrable_of_hasCompactSupport hComp
  have hA : MeasurableSet A := isClosed_tsupport _ |>.measurableSet
  have hP : IntegrableOn (fun x => |deriv p x|) A :=
    hpC.continuous_deriv_one.abs.continuousOn.integrableOn_compact hχComp
  have hH : 0 ≤ H := (abs_nonneg _).trans (hχBound 0)
  have hOut : (∫ x in Aᶜ, |d x|) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hSub h)), abs_zero]
  refine ⟨hI, ?_⟩
  change (∫ x, |d x|) ≤ _
  rw [← integral_add_compl hA hI.abs, hOut, add_zero]
  calc
    _ ≤ ∫ x in A, H * p x + |deriv p x| :=
      setIntegral_mono_on hI.abs.integrableOn ((hp.const_mul H).integrableOn.add hP)
        hA (fun x _ => abs_deriv_deriv_cutoffShiftPrimitive_le hχ hpC hχRange hp₀ hχBound x)
    _ = H * (∫ x in A, p x) + ∫ x in A, |deriv p x| := by
      rw [integral_add (hp.const_mul H).integrableOn hP, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (setIntegral_le_integral hp (ae_of_all _ hp₀)) hH) le_rfl

end LevyProbe
