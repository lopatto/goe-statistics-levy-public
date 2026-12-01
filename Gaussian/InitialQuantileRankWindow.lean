module

public import Gaussian.QuantileInputDensityBounds
public import Gaussian.MixedClassicalCenterBracket

/-! A matched initial rank and a bulk density floor fix the real label chart. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- A positive bulk density places every real label in the corresponding
physical window, with its exact cumulative rank and signed displacement.
The two endpoint charts can use distinct additive rank offsets. -/
theorem classicalSpectralLabel_mem_of_center_density_floor
    {F ρ : ℝ → ℝ} (hF : Continuous F) (hMono : Monotone F)
    {N p E R c j₀ j : ℝ} (hN : 0 < N) (hR : 0 < R) (hc : 0 < c)
    (hRank : F E = (j₀+p)/N)
    (hDer : ∀ e ∈ Icc (E-R) (E+R), HasDerivAt F (ρ e) e)
    (hFloor : ∀ e ∈ Icc (E-R) (E+R), c ≤ ρ e)
    (hj : |j-j₀| < N*(c*R)) :
    let x := classicalSpectralLabel F N p j
    x ∈ Ioo (E-R) (E+R) ∧ F x = (j+p)/N ∧ |x-E| ≤ |j-j₀|/(N*c) := by
  let J := Icc (E-R) (E+R)
  have hDiff : DifferentiableOn ℝ F (interior J) := by
    intro x hx
    exact (hDer x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hGrow : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → c*(y-x) ≤ F y-F x :=
    (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hF.continuousOn hDiff
      (fun e he => by rw [(hDer e (interior_subset he)).deriv]; exact hFloor e (interior_subset he))
  have hEq : (j+p)/N-F E = (j-j₀)/N := by rw [hRank,div_sub_div_same]; congr 1; ring
  have hj' : |(j+p)/N-F E| < c*R := by
    rw [hEq,abs_div,abs_of_pos hN]
    exact (div_lt_iff₀ hN).mpr (by simpa only [mul_comm] using hj)
  obtain ⟨hWin,hMass,hDist⟩ := classicalSpectralLocation_local_rank_of_slope hR hc hMono
    hF.continuousOn hGrow hj'
  refine ⟨hWin,hMass,hDist.trans_eq ?_⟩
  rw [hEq,abs_div,abs_of_pos hN,div_div]

end LevyProbe
