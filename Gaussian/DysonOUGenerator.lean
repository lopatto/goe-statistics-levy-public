module

public import Gaussian.GOERigidityAdapter

/-! Generator identity for the deterministic clock and dilation from Dyson OU to additive DBM. -/

@[expose] public section

noncomputable section

open MeasureTheory Rigidity
open scoped BigOperators

namespace LevyProbe

/-- The reciprocal-gap drift in the real additive Dyson equation. -/
def dysonRepulsion {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹

/-- The generator coefficients of the real additive Dyson Brownian motion in LSY (2.10). -/
def additiveDysonGen (n : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, pderiv i (pderiv i f) x + ∑ i, dysonRepulsion x i * pderiv i f x

private theorem pderiv_dilation {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    pderiv i (fun y => f (c • y)) x = c * pderiv i f (c • x) := by
  simp only [pderiv, fderiv_comp_smul, smul_apply, smul_eq_mul]

private theorem pderiv_pderiv_dilation {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    pderiv i (pderiv i (fun y => f (c • y))) x = c^2 * pderiv i (pderiv i f) (c • x) := by
  rw [show pderiv i (fun y => f (c • y)) = c • (fun y => pderiv i f (c • y)) from
    funext fun y => pderiv_dilation c f y i]
  have h : pderiv i (c • (fun y => pderiv i f (c • y))) x =
      c * pderiv i (fun y => pderiv i f (c • y)) x := by
    simp only [pderiv, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  rw [h, pderiv_dilation]
  ring

private theorem inverseGapSum_dilation {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, ((c • x) i - (c • x) j)⁻¹) =
      c⁻¹ * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, mul_inv_rev, mul_comm]

/-- With a dilation of factor `c`, the radial derivative of the dilation cancels the confining
drift in the real OU generator. The factor `c²` matches the derivative of the additive clock. -/
theorem dysonGen_dilation_add_radial {n : ℕ} {c : ℝ} (hc : 0 < c) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    dysonGen 1 n (fun y => f (c • y)) x + (∑ i, (c • x) i * pderiv i f (c • x)) / 2 =
      c^2 * additiveDysonGen n f (c • x) := by
  have hc' : c^2 * c⁻¹ = c := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  have h₂ : (∑ i, pderiv i (pderiv i (fun y => f (c • y))) x) =
      c^2 * ∑ i, pderiv i (pderiv i f) (c • x) := by
    simp_rw [pderiv_pderiv_dilation, Finset.mul_sum]
  have h₁ (i : Fin n) :
      (-x i / 2 + (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) *
          pderiv i (fun y => f (c • y)) x + (c • x) i * pderiv i f (c • x) / 2 =
        c^2 * (((n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ((c • x) i - (c • x) j)⁻¹) *
          pderiv i f (c • x)) := by
    rw [inverseGapSum_dilation, pderiv_dilation, Pi.smul_apply, smul_eq_mul]
    let R := ∑ j ∈ Finset.univ.erase i, (x i - x j)⁻¹
    let D := pderiv i f (c • x)
    change (-x i / 2 + (n : ℝ)⁻¹ * R) * (c * D) + (c * x i) * D / 2 =
      c^2 * ((n : ℝ)⁻¹ * (c⁻¹ * R) * D)
    calc
      _ = c * ((n : ℝ)⁻¹ * R * D) := by ring
      _ = _ := by linear_combination -((n : ℝ)⁻¹ * R * D) * hc'
  unfold dysonGen additiveDysonGen dysonRepulsion
  rw [one_mul, h₂, Finset.sum_div, add_assoc, ← Finset.sum_add_distrib]
  simp_rw [h₁]
  rw [← Finset.mul_sum, mul_add]
  ring

/-- The OU dilation sends the instantaneous radial derivative to the one appearing in the
generator identity. -/
theorem hasDerivAt_expHalf_smul_DysonObservable {n : ℕ} (u : ℝ) (x : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : DifferentiableAt ℝ f (Real.exp (u / 2) • x)) :
    HasDerivAt (fun t => f (Real.exp (t / 2) • x))
      ((∑ i, (Real.exp (u / 2) • x) i * pderiv i f (Real.exp (u / 2) • x)) / 2) u := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (Real.exp (u / 2) / 2) u := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id u).div_const 2).exp
  have hd := hf.hasFDerivAt.comp_hasDerivAt u (he.smul_const x)
  have hBasis : (Real.exp (u / 2) / 2) • x =
      ∑ i, (((Real.exp (u / 2) • x) i) / 2) • (Pi.single i 1 : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_comm, mul_div_assoc]
  have hD : fderiv ℝ f (Real.exp (u / 2) • x) ((Real.exp (u / 2) / 2) • x) =
      (∑ i, (Real.exp (u / 2) • x) i * pderiv i f (Real.exp (u / 2) • x)) / 2 := by
    rw [hBasis, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, smul_eq_mul, pderiv]
    ring
  exact hD ▸ hd

/-- The dilation of a real Dyson OU observable satisfies the additive generator relation
with the clock derivative `exp u`. -/
theorem dysonGen_expHalf_dilation_add_deriv {n : ℕ} (u : ℝ) (x : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : DifferentiableAt ℝ f (Real.exp (u / 2) • x)) :
    dysonGen 1 n (fun y => f (Real.exp (u / 2) • y)) x +
      deriv (fun t => f (Real.exp (t / 2) • x)) u =
        Real.exp u * additiveDysonGen n f (Real.exp (u / 2) • x) := by
  rw [(hasDerivAt_expHalf_smul_DysonObservable u x f hf).deriv,
    dysonGen_dilation_add_radial (Real.exp_pos _) f x, pow_two, ← Real.exp_add,
    show u / 2 + u / 2 = u by ring]


/-- On the distinct chamber, the matrix OU generator applied to an invariant lift becomes
the additive Dyson generator after the clock and dilation change. -/
theorem matrix_ouGen_add_deriv_eq_additiveDysonGen {n : ℕ} (u : ℝ)
    {x : Fin n → ℝ} (hx : x ∈ chamber n) (f : (Fin n → ℝ) → ℝ)
    (hf : DifferentiableAt ℝ f (Real.exp (u / 2) • x)) {Φ : Herm ℝ n → ℝ}
    (hΦ : Herm.IsInvariant Φ) (h₂ : ContDiff ℝ 2 Φ)
    (hLift : ∀ y, Φ (Herm.diag y) = f (Real.exp (u / 2) • y)) :
    ouGen (gaussVar ℝ n) Φ (Herm.diag x) +
      deriv (fun t => f (Real.exp (t / 2) • x)) u =
        Real.exp u * additiveDysonGen n f (Real.exp (u / 2) • x) := by
  rw [ouGen_diag_eq_dysonGen hΦ h₂ (show StrictMono x from hx).injective,
    show betaF ℝ = 1 by simp [betaF], funext hLift]
  exact dysonGen_expHalf_dilation_add_deriv u x f hf

end LevyProbe
