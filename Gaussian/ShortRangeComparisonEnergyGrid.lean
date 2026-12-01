module

public import Gaussian.ShortRangeComparisonEnergyTail
public import Gaussian.TimeSpaceItoTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact comparison-energy mesh decomposition with its three residuals. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- The drift of one coordinate in the squared comparison error. -/
def shortRangeComparisonEnergyCellDrift (diff timeDeriv grad hess amplitudeDrift particleDrift brownianScale : ℝ) : ℝ :=
  2*diff*(amplitudeDrift-(timeDeriv+grad*particleDrift+hess*brownianScale^2/2))+grad^2*brownianScale^2

/-- The multiplier of the centered squared Brownian increment. -/
def shortRangeComparisonEnergyQuadraticCoeff (scale diff grad hess brownianScale : ℝ) : ℝ :=
  scale*(grad^2*brownianScale^2-diff*hess*brownianScale^2)

/-- `universalityperturbation2`: telescoping the scalar Itô mesh expansion
gives the normalized energy remainder minus its predictable linear
noise. The other contributions are the centered quadratic sum, the
Taylor errors, and the drift-rectangle approximation. -/
theorem abs_shortRangeComparisonEnergyMeshRemainder_sub_linear_le {ι : Type*} [Fintype ι]
    {scale : ℝ} (hScale : 0 ≤ scale) (brownianScale integralDrift : ℝ) (m : ℕ) (time : ℕ → ℝ)
    (w f ft grad hess ampDrift particleDrift noise : ℕ → ι → ℝ) :
    let v (j : ℕ) (i : ι) := w j i-f j i
    let Δ (j : ℕ) := time (j+1)-time j
    let fD (j : ℕ) (i : ι) := ft j i+grad j i*particleDrift j i+hess j i*brownianScale^2/2
    let fB (j : ℕ) (i : ι) := grad j i*brownianScale*noise j i+
      (hess j i*brownianScale^2/2)*((noise j i)^2-Δ j)
    let error (j : ℕ) (i : ι) := 2*|v j i| *
      (|w (j+1) i-w j i-ampDrift j i*Δ j|+|f (j+1) i-f j i-fD j i*Δ j-fB j i|)+
      |v (j+1) i-v j i+grad j i*brownianScale*noise j i| *
      |v (j+1) i-v j i-grad j i*brownianScale*noise j i|
    let rectangle := ∑ j ∈ Finset.range m,
      scale*(∑ i, shortRangeComparisonEnergyCellDrift (v j i) (ft j i) (grad j i) (hess j i)
        (ampDrift j i) (particleDrift j i) brownianScale)*Δ j
    let linear := ∑ j ∈ Finset.range m, ∑ i, (-2*scale*v j i*grad j i*brownianScale)*noise j i
    let quadratic := ∑ j ∈ Finset.range m, ∑ i,
      shortRangeComparisonEnergyQuadraticCoeff scale (v j i) (grad j i) (hess j i) brownianScale*((noise j i)^2-Δ j)
    |scale*(∑ i, (v m i)^2)-scale*(∑ i, (v 0 i)^2)-integralDrift-linear| ≤
      |quadratic|+scale*(∑ j ∈ Finset.range m, ∑ i, error j i) + |rectangle-integralDrift| := by
  dsimp only
  let v (j : ℕ) (i : ι) := w j i-f j i
  let Δ (j : ℕ) := time (j+1)-time j
  let fD (j : ℕ) (i : ι) := ft j i+grad j i*particleDrift j i+hess j i*brownianScale^2/2
  let fB (j : ℕ) (i : ι) := grad j i*brownianScale*noise j i+
    (hess j i*brownianScale^2/2)*((noise j i)^2-Δ j)
  let error (j : ℕ) (i : ι) := 2*|v j i| *
    (|w (j+1) i-w j i-ampDrift j i*Δ j|+|f (j+1) i-f j i-fD j i*Δ j-fB j i|)+
    |v (j+1) i-v j i+grad j i*brownianScale*noise j i| *
    |v (j+1) i-v j i-grad j i*brownianScale*noise j i|
  let E (j : ℕ) := scale*(∑ i, (v j i)^2)
  let D (j : ℕ) (i : ι) := scale*shortRangeComparisonEnergyCellDrift (v j i) (ft j i)
    (grad j i) (hess j i) (ampDrift j i) (particleDrift j i) brownianScale*Δ j
  let L (j : ℕ) (i : ι) := (-2*scale*v j i*grad j i*brownianScale)*noise j i
  let Q (j : ℕ) (i : ι) := shortRangeComparisonEnergyQuadraticCoeff scale (v j i) (grad j i) (hess j i)
    brownianScale*((noise j i)^2-Δ j)
  let residual (j : ℕ) (i : ι) := scale*((v (j+1) i)^2-(v j i)^2)-D j i-L j i-Q j i
  let rectangle := ∑ j ∈ Finset.range m, ∑ i, D j i
  let linear := ∑ j ∈ Finset.range m, ∑ i, L j i
  let quadratic := ∑ j ∈ Finset.range m, ∑ i, Q j i
  let total := ∑ j ∈ Finset.range m, ∑ i, residual j i
  have hStep (j : ℕ) (i : ι) : |residual j i| ≤ scale*error j i := by
    let R := (v (j+1) i)^2-(v j i)^2-
      shortRangeComparisonEnergyCellDrift (v j i) (ft j i) (grad j i) (hess j i)
        (ampDrift j i) (particleDrift j i) brownianScale*Δ j-
      (-2*v j i*grad j i*brownianScale*noise j i+
        shortRangeComparisonEnergyQuadraticCoeff 1 (v j i) (grad j i) (hess j i) brownianScale*((noise j i)^2-Δ j))
    have hEq : residual j i = scale*R := by
      dsimp only [residual,D,L,Q,R,shortRangeComparisonEnergyQuadraticCoeff]
      ring
    have hBound : |R| ≤ error j i := by
      have h := abs_time_space_itoErrorSquareStep_le (w j i) (w (j+1) i) (f j i) (f (j+1) i)
        (ft j i) (grad j i) (hess j i) (ampDrift j i) (particleDrift j i) (noise j i) brownianScale (Δ j)
      simpa only [R,error,v,fD,fB,shortRangeComparisonEnergyCellDrift,shortRangeComparisonEnergyQuadraticCoeff,one_mul] using h
    rw [hEq,abs_mul,abs_of_nonneg hScale]
    exact mul_le_mul_of_nonneg_left hBound hScale
  have hCell (j : ℕ) : (∑ i, residual j i) = E (j+1)-E j-(∑ i, D j i)-(∑ i, L j i)-(∑ i, Q j i) := by
    unfold residual E
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,mul_sub]
  have hTel : total = E m-E 0-rectangle-linear-quadratic := by
    unfold total rectangle linear quadratic
    simp_rw [hCell]
    simp only [Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub]
  have hNorm : |total| ≤ scale*(∑ j ∈ Finset.range m, ∑ i, error j i) := by
    unfold total
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hStep j i)).trans_eq ?_
    simp only [← Finset.mul_sum]
  have hRectangle : rectangle = ∑ j ∈ Finset.range m,
      scale*(∑ i, shortRangeComparisonEnergyCellDrift (v j i) (ft j i) (grad j i) (hess j i)
        (ampDrift j i) (particleDrift j i) brownianScale)*Δ j := by
    unfold rectangle D
    simp only [← Finset.sum_mul,← Finset.mul_sum]
  change |E m-E 0-integralDrift-linear| ≤ |quadratic| + scale*(∑ j ∈ Finset.range m, ∑ i,error j i) + _
  rw [← hRectangle, show E m-E 0-integralDrift-linear = quadratic+total+(rectangle-integralDrift) by rw [hTel]; ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hNorm)) le_rfl)

end LevyProbe
