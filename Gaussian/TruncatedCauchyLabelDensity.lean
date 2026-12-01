module

public import Gaussian.TruncatedCauchyScaling
public import Gaussian.TruncatedCauchyDerivativeProfile

/-! The cutoff probability density in unfolded label coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

namespace LevyProbe

/-- The probability density in the coordinate obtained by multiplying
physical energy differences by the local density. -/
def truncatedCauchyLabelDensity (time density cutoff : ℝ≥0) (x : ℝ) : ℝ :=
  (density : ℝ)⁻¹ * truncatedCauchyLebesgueDensity time density cutoff (x/(density : ℝ))

/-- Dilation gives the label density by scaling time and cutoff together. -/
theorem truncatedCauchyLabelDensity_eq_scaled {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    truncatedCauchyLabelDensity time density cutoff =
      truncatedCauchyLebesgueDensity (density*time) density (density*cutoff) := by
  funext x
  have hρ : 0 < (density : ℝ) := hDensity
  have h := truncatedCauchyLebesgueDensity_mul_space_time_cutoff hDensity hTime hDensity hCutoff
    (x/(density : ℝ))
  rw [mul_div_cancel₀ x hρ.ne'] at h
  exact h.symm

/-- The unfolded law is exactly the pushforward of the physical cutoff law. -/
theorem map_mul_truncatedCauchyLaw_eq_labelDensity {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    (truncatedCauchyLaw time density cutoff : Measure ℝ).map ((density : ℝ) * ·) =
      volume.withDensity fun x => ENNReal.ofReal (truncatedCauchyLabelDensity time density cutoff x) := by
  rw [map_mul_truncatedCauchyLaw hDensity, truncatedCauchyLabelDensity_eq_scaled hTime hDensity hCutoff]
  exact (truncatedCauchyLebesgueDensity_spec (mul_pos hDensity hTime) hDensity (mul_pos hDensity hCutoff)).2

/-- `universalityperturbation2`: the profile of LSY v4 (3.11) has unit
mass in the unfolded label coordinate. The discrete sampling factor enters
through the separate coefficient identity. -/
theorem truncatedCauchyLabelDensity_mass {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    (∀ x, 0 ≤ truncatedCauchyLabelDensity time density cutoff x) ∧
      Integrable (truncatedCauchyLabelDensity time density cutoff) ∧
        (∫ x, truncatedCauchyLabelDensity time density cutoff x) = 1 := by
  rw [truncatedCauchyLabelDensity_eq_scaled hTime hDensity hCutoff]
  exact ⟨(truncatedCauchyLebesgueDensity_spec (mul_pos hDensity hTime) hDensity (mul_pos hDensity hCutoff)).1,
    truncatedCauchyLebesgueDensity_mass (mul_pos hDensity hTime) hDensity (mul_pos hDensity hCutoff)⟩

theorem even_truncatedCauchyLabelDensity {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    Function.Even (truncatedCauchyLabelDensity time density cutoff) := by
  rw [truncatedCauchyLabelDensity_eq_scaled hTime hDensity hCutoff]
  exact even_truncatedCauchyLebesgueDensity (mul_pos hDensity hTime) hDensity (mul_pos hDensity hCutoff)

theorem contDiff_truncatedCauchyLabelDensity {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (truncatedCauchyLabelDensity time density cutoff) := by
  rw [truncatedCauchyLabelDensity_eq_scaled hTime hDensity hCutoff]
  exact contDiff_truncatedCauchyLebesgueDensity (mul_pos hDensity hTime) hDensity (mul_pos hDensity hCutoff)

/-- `universalityperturbation2`: physical mesh sampling and unfolded label
sampling give the same coefficient, with one factor of `N⁻¹` in the unfolded
coordinate. -/
theorem mesh_mul_truncatedCauchyLebesgueDensity_eq_label {time density cutoff : ℝ≥0}
    (hDensity : 0 < density) (N x : ℝ) :
    (N*(density : ℝ))⁻¹ * truncatedCauchyLebesgueDensity time density cutoff x =
      N⁻¹ * truncatedCauchyLabelDensity time density cutoff ((density : ℝ)*x) := by
  have hρ : 0 < (density : ℝ) := hDensity
  unfold truncatedCauchyLabelDensity
  rw [mul_div_cancel_left₀ x hρ.ne', mul_inv, mul_assoc]

private theorem cauchyPDFReal_labelScale_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (x : ℝ) :
    cauchyPDFReal 0 (Real.toNNReal (a*t)) x ≤
      ((a/Real.pi)*(1+(a^2)⁻¹))*t/(x^2+t^2) := by
  have hDenom : x^2+t^2 ≤ (1+(a^2)⁻¹)*(x^2+(a*t)^2) := by
    have hEq : (1+(a^2)⁻¹)*(x^2+(a*t)^2) = x^2+t^2+((a^2)⁻¹*x^2+(a*t)^2) := by
      field_simp [ha.ne']
      ring
    rw [hEq]
    exact le_add_of_nonneg_right (by positivity)
  have hRatio : 1/(x^2+(a*t)^2) ≤ (1+(a^2)⁻¹)/(x^2+t^2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hDenom)
  rw [cauchyPDFReal_def, sub_zero, Real.coe_toNNReal _ (mul_pos ha ht).le]
  calc
    _ = (a/Real.pi)*t*(1/(x^2+(a*t)^2)) := by ring
    _ ≤ (a/Real.pi)*t*((1+(a^2)⁻¹)/(x^2+t^2)) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = _ := by ring

/-- `universalityperturbation2`: the unfolded label profile and all its
fixed-order spatial derivatives satisfy the probability-density bounds of
LSY v4 (3.11)–(3.12) in the cutoff-time window. -/
theorem abs_iteratedDeriv_truncatedCauchyLabelDensity_le_time_profile {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hTimeCutoff : time ≤ cutoff) (k : ℕ) (x : ℝ) :
    let a := Real.pi*(density : ℝ)^2
    let C := 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*((k.factorial : ℝ)/a^k)*
      ((a/Real.pi)*(1+(a^2)⁻¹))
    |iteratedDeriv k (truncatedCauchyLabelDensity time density cutoff) x| ≤
      (C/(time : ℝ)^k)*(time : ℝ)/(x^2+(time : ℝ)^2) := by
  let a := Real.pi*(density : ℝ)^2
  let γ := a*(time : ℝ)
  let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
  let K := (a/Real.pi)*(1+(a^2)⁻¹)
  let C := 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*((k.factorial : ℝ)/a^k)*K
  have hCutoff := hTime.trans_le hTimeCutoff
  have ht : 0 < (time : ℝ) := hTime
  have hρ : 0 < (density : ℝ) := hDensity
  have hη : 0 < (cutoff : ℝ) := hCutoff
  have ha : 0 < a := by dsimp only [a]; positivity
  have hγ : 0 < γ := mul_pos ha ht
  have hu : u ≤ 2*(density : ℝ) := by
    have hTimeCutoff' : (time : ℝ) ≤ (cutoff : ℝ) := hTimeCutoff
    calc
      _ = (2*(density : ℝ))*((time : ℝ)/(cutoff : ℝ)) := by dsimp only [u]; ring
      _ ≤ (2*(density : ℝ))*1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hη).mpr hTimeCutoff') (by positivity)
      _ = _ := mul_one _
  have hScale : Real.pi*(density : ℝ)*(↑(density*time) : ℝ) = γ := by
    rw [NNReal.coe_mul]
    dsimp only [γ, a]
    ring
  have hRate : 2*(↑(density*time) : ℝ)*(density : ℝ)/(↑(density*cutoff) : ℝ) = u := by
    rw [NNReal.coe_mul, NNReal.coe_mul, show 2*((density : ℝ)*(time : ℝ))*(density : ℝ) =
      (density : ℝ)*(2*(time : ℝ)*(density : ℝ)) by ring, mul_div_mul_left _ _ hρ.ne']
  have h := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le
    (mul_pos hDensity hTime) hDensity (mul_pos hDensity hCutoff) k x
  dsimp only at h
  rw [hScale, hRate, Real.coe_toNNReal _ hγ.le] at h
  rw [truncatedCauchyLabelDensity_eq_scaled hTime hDensity hCutoff]
  change _ ≤ (C/(time : ℝ)^k)*(time : ℝ)/(x^2+(time : ℝ)^2)
  calc
    _ ≤ 3*Real.exp (u*(Real.pi+1))*((k.factorial : ℝ)/γ^k)*cauchyPDFReal 0 (Real.toNNReal γ) x := h
    _ ≤ 3*Real.exp (u*(Real.pi+1))*((k.factorial : ℝ)/γ^k)*(K*(time : ℝ)/(x^2+(time : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (cauchyPDFReal_labelScale_le ha ht x) (by positivity)
    _ ≤ 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*((k.factorial : ℝ)/γ^k)*
        (K*(time : ℝ)/(x^2+(time : ℝ)^2)) := by
      have hK : 0 ≤ K := by dsimp only [K]; positivity
      gcongr
    _ = _ := by
      dsimp only [γ, C]
      simp only [div_eq_mul_inv, mul_pow, mul_inv]
      ring

/-- The nonnegative label profile has a single reciprocal-quadratic
envelope throughout the cutoff-time window, with a density-only constant. -/
theorem exists_truncatedCauchyLabelDensity_le_time_profile {density : ℝ≥0} (hDensity : 0 < density) :
    ∃ C : ℝ, 0 < C ∧ ∀ (time cutoff : ℝ≥0) (x : ℝ), 0 < time → time ≤ cutoff →
      truncatedCauchyLabelDensity time density cutoff x ≤ C*(time : ℝ)/(x^2+(time : ℝ)^2) := by
  let a := Real.pi*(density : ℝ)^2
  let C := 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*((a/Real.pi)*(1+(a^2)⁻¹))
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro time cutoff x hTime hTimeCutoff
  have h := abs_iteratedDeriv_truncatedCauchyLabelDensity_le_time_profile hTime hDensity hTimeCutoff 0 x
  dsimp only at h
  refine (le_abs_self _).trans ?_
  simpa only [C, a, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one] using h

end LevyProbe
