module

public import Gaussian.ActualInterpolationInitialRank
public import Gaussian.CentralLabelInverseGeometry

/-! Exact finite normalized mass on every open part of the smooth initial interpolation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The true initial full-left distribution has the reciprocal-label
density on an energy window strictly separated from the exterior particles. -/
theorem interpolationReference_initialCDF_density_of_separation
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hQ : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (v : Fin n → ℝ) {J : Set ℝ} (hJ : IsOpen J)
    (hWin : J ⊆ Ioo (ψ lo) (ψ hi)) {L : ℝ} (hL : 0 < L)
    (hDer : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x ∧
      0 < deriv ψ x ∧ deriv ψ x ≤ L/(n : ℝ))
    (hLeft : ∀ E ∈ J, ∀ i < lo, v i < E)
    (hRight : ∀ E ∈ J, ∀ i > hi, E < v i) :
    let μ := interpolationReferenceMeasure p lo hi ψ v
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
    let q := classicalSpectralLocation (clampedCentralLabel lo hi hℝ ψ)
    ∀ E ∈ J, μ {E} = 0 ∧ μ.real (Iic E) = (q E+p)/(n : ℝ) ∧
        1/L ≤ ((n : ℝ)*deriv ψ (q E))⁻¹ ∧
        HasDerivAt (fun e => μ.real (Iic e)) ((n : ℝ)*deriv ψ (q E))⁻¹ E := by
  intro μ hℝ q E hE
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hInv (e : ℝ) (he : e ∈ J) := inverseCentralLabel_mem_and_eq hℝ hC hS (hWin he)
  have hD (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) := (hDer x hx).1
  have hPos (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) := (hDer x hx).2.1
  have hMass (e : ℝ) (he : e ∈ J) :
      μ {e} = 0 ∧ μ.real (Iic e) = (q e+p)/N := by
    obtain ⟨hq,hqEq⟩ := hInv e he
    have hStart := interpolationReferenceMeasure_real_Iic_path_of_exterior_separation hp₀ hp₁ h hQ hC hS hD hPos v hq
      (fun i hi => hqEq.symm ▸ hLeft e he i hi) (fun i hi => hqEq.symm ▸ hRight e he i hi)
    rw [hqEq] at hStart
    exact hStart
  have hDerivative := ((hasDerivAt_inverseCentralLabel hℝ hC hS (hWin hE) hD hPos).add_const p).div_const N
  have hSize : N*deriv ψ (q E) ≤ L := by
    have h := mul_le_mul_of_nonneg_left (hDer _ (hInv E hE).1).2.2 hN.le
    change N*deriv ψ (q E) ≤ N*(L/N) at h
    exact h.trans_eq (mul_div_cancel₀ L hN.ne')
  have hPosD := mul_pos hN (hPos _ (hInv E hE).1)
  have hBound : 1/L ≤ (N*deriv ψ (q E))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hPosD hSize
  have hSlope : (deriv ψ (q E))⁻¹/N = (N*deriv ψ (q E))⁻¹ := by
    rw [div_eq_mul_inv,mul_inv_rev]
  refine ⟨(hMass E hE).1,(hMass E hE).2,hBound,?_⟩
  rw [hSlope] at hDerivative
  apply hDerivative.congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds hE] with e he
  exact (hMass e he).2

end LevyProbe
