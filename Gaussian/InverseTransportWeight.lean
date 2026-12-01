module

public import Gaussian.InverseTransportDensityBounds

/-! Derivatives of the initial pole displacement expressed in physical energy. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The first physical-energy derivative of a weight transported by the inverse label map. -/
def inverseTransportWeightFirst (weight' slope inverse : ℝ → ℝ) (E : ℝ) : ℝ :=
  weight' (inverse E)/slope (inverse E)

/-- Its second derivative contains the exact derivative of the inverse slope. -/
def inverseTransportWeightSecond (weight' weight'' slope slope' inverse : ℝ → ℝ)
    (E : ℝ) : ℝ :=
  (weight'' (inverse E)*slope (inverse E)-weight' (inverse E)*slope' (inverse E))/
    (slope (inverse E))^3

theorem hasDerivAt_inverseTransportWeight {E : ℝ} {weight weight' slope inverse : ℝ → ℝ}
    (hI : HasDerivAt inverse (slope (inverse E))⁻¹ E)
    (hW : HasDerivAt weight (weight' (inverse E)) (inverse E)) :
    HasDerivAt (fun e => weight (inverse e)) (inverseTransportWeightFirst weight' slope inverse E) E := by
  simpa only [inverseTransportWeightFirst,div_eq_mul_inv,Function.comp_apply,Function.comp_def]
    using hW.comp E hI

theorem hasDerivAt_inverseTransportWeightFirst {E : ℝ}
    {weight' weight'' slope slope' inverse : ℝ → ℝ} (h₀ : slope (inverse E) ≠ 0)
    (hI : HasDerivAt inverse (slope (inverse E))⁻¹ E)
    (hW : HasDerivAt weight' (weight'' (inverse E)) (inverse E))
    (hS : HasDerivAt slope (slope' (inverse E)) (inverse E)) :
    HasDerivAt (inverseTransportWeightFirst weight' slope inverse)
      (inverseTransportWeightSecond weight' weight'' slope slope' inverse E) E := by
  have h := (hW.comp E hI).div (hS.comp E hI) h₀
  convert h using 1
  · funext x
    simp only [inverseTransportWeightFirst,Pi.div_apply,Function.comp_apply]
  unfold inverseTransportWeightSecond
  simp only [Function.comp_apply]
  field_simp [h₀]

/-- The interpolation displacement has bounded first derivative and
second derivative of order (1/t_0) in physical energy. -/
theorem inverseTransportWeight_derivative_scales
    {N t c C D₁ D₂ B E : ℝ} (hN : 0 < N) (ht : 0 < t) (hc : 0 < c)
    {weight' weight'' slope slope' inverse : ℝ → ℝ}
    (h₀ : slope (inverse E) ∈ Icc (c/N) (C/N))
    (h₁ : |weight' (inverse E)| ≤ D₁/N) (h₂ : |weight'' (inverse E)| ≤ D₂/(N^2*t))
    (hS : |slope' (inverse E)| ≤ B/(N^2*t)) :
    |inverseTransportWeightFirst weight' slope inverse E| ≤ D₁/c ∧
    |inverseTransportWeightSecond weight' weight'' slope slope' inverse E| ≤
      (D₂*C+D₁*B)/(c^3*t) := by
  let u := slope (inverse E)
  let d := slope' (inverse E)
  let v := weight' (inverse E)
  let v' := weight'' (inverse E)
  have hu : 0 < u := (div_pos hc hN).trans_le h₀.1
  have hC : 0 ≤ C/N := (hu.trans_le h₀.2).le
  have hNon : 0 ≤ D₁/N := (abs_nonneg _).trans h₁
  constructor
  · change |v/u| ≤ _
    rw [abs_div,abs_of_pos hu]
    refine ((div_le_div_of_nonneg_right h₁ hu.le).trans
      (div_le_div_of_nonneg_left hNon (div_pos hc hN) h₀.1)).trans_eq ?_
    field_simp [hN.ne',hc.ne']
  · change |(v'*u-v*d)/u^3| ≤ _
    rw [abs_div,abs_of_pos (pow_pos hu _)]
    have hNum : |v'*u-v*d| ≤ (D₂/(N^2*t))*(C/N)+(D₁/N)*(B/(N^2*t)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos hu]
      exact add_le_add (mul_le_mul h₂ h₀.2 hu.le ((abs_nonneg _).trans h₂))
        (mul_le_mul h₁ hS (abs_nonneg _) hNon)
    refine ((div_le_div_of_nonneg_right hNum (pow_nonneg hu.le _)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hNum) (pow_pos (div_pos hc hN) _)
        (pow_le_pow_left₀ (div_pos hc hN).le h₀.1 _))).trans_eq ?_
    field_simp [hN.ne',hc.ne',ht.ne']

/-- The preceding formulas provide the actual first two derivatives of a
transported label weight throughout its physical interior. -/
theorem transportedLabelWeight_derivative_bounds
    {J : Set ℝ} (hJ : IsOpen J) {N t c C D₁ D₂ B : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hc : 0 < c)
    {weight slope inverse : ℝ → ℝ}
    (hI : ∀ E ∈ J, HasDerivAt inverse (slope (inverse E))⁻¹ E)
    (hW : ∀ E ∈ J, DifferentiableAt ℝ weight (inverse E) ∧
      DifferentiableAt ℝ (deriv weight) (inverse E) ∧
      |deriv weight (inverse E)| ≤ D₁/N ∧
      |deriv (deriv weight) (inverse E)| ≤ D₂/(N^2*t))
    (hS : ∀ E ∈ J, slope (inverse E) ∈ Icc (c/N) (C/N) ∧
      DifferentiableAt ℝ slope (inverse E) ∧ |deriv slope (inverse E)| ≤ B/(N^2*t)) :
    let g := fun E => weight (inverse E)
    ∀ E ∈ J, DifferentiableAt ℝ g E ∧ DifferentiableAt ℝ (deriv g) E ∧
      |deriv g E| ≤ D₁/c ∧ |deriv (deriv g) E| ≤ (D₂*C+D₁*B)/(c^3*t) := by
  intro g E he
  have hFirst (x : ℝ) (hx : x ∈ J) :
      HasDerivAt g (inverseTransportWeightFirst (deriv weight) slope inverse x) x :=
    hasDerivAt_inverseTransportWeight (hI x hx) (hW x hx).1.hasDerivAt
  have hPos : 0 < slope (inverse E) := (div_pos hc hN).trans_le (hS E he).1.1
  have h₂ := hasDerivAt_inverseTransportWeightFirst hPos.ne' (hI E he)
    (hW E he).2.1.hasDerivAt (hS E he).2.1.hasDerivAt
  have hSecond : HasDerivAt (deriv g)
      (inverseTransportWeightSecond (deriv weight) (deriv (deriv weight)) slope (deriv slope) inverse E) E :=
    h₂.congr_of_eventuallyEq (Filter.mem_of_superset (hJ.mem_nhds he) fun x hx => (hFirst x hx).deriv)
  have hBound := inverseTransportWeight_derivative_scales hN ht hc (hS E he).1
    (hW E he).2.2.1 (hW E he).2.2.2 (hS E he).2.2
  refine ⟨(hFirst E he).differentiableAt,hSecond.differentiableAt,?_,?_⟩
  · rw [(hFirst E he).deriv]
    exact hBound.1
  · rw [hSecond.deriv]
    exact hBound.2

end LevyProbe
