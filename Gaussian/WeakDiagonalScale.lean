module

public import Gaussian.DeformedSchurError

/-! Uniform Schur-error scale once the nearby trace is bounded. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The Schur threshold is of order the characteristic height times
`L²/√(nη)` when the nearby minor trace is bounded. -/
theorem deformedDiagonalSchurThreshold_le {N η s v c T L m : ℝ}
    (hN : 0 < N) (hη : 0 < η) (hs : 0 ≤ s) (hc : 0 < c) (hL : 1 ≤ L)
    (hFloor : 1 ≤ N*η) (hHt : η+c*s ≤ v) (hBound : m ≤ T) :
    let C := 4*(1+1/c)+200000*Real.sqrt T/c+2/c
    (2*L)*(Real.sqrt s*(Real.sqrt N)⁻¹*Real.sqrt 2) +
      200000*L^2*s*Real.sqrt (m/(N*η)) + 2*s/(N*η) ≤
      C*L^2*v/(Real.sqrt (N*η)) := by
  intro C
  let p := Real.sqrt (N*η)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLL : L ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have hv : 0 < v := (add_pos_of_pos_of_nonneg hη (mul_nonneg hc.le hs)).trans_le hHt
  have hp : 0 < p := Real.sqrt_pos.2 (mul_pos hN hη)
  have hp1 : 1 ≤ p := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hFloor
  have hpsq : p^2 = N*η := Real.sq_sqrt (by positivity)
  have hηv : η ≤ v := (le_add_of_nonneg_right (mul_nonneg hc.le hs)).trans hHt
  have hsv : s ≤ v/c := by
    apply (le_div_iff₀ hc).2
    linarith only [hHt,hη]
  have hRoot : Real.sqrt s*Real.sqrt η ≤ (1+1/c)*v := by
    have hsqrt := Real.sq_sqrt hs
    have hEsqrt := Real.sq_sqrt hη.le
    have hScale : Real.sqrt s*Real.sqrt η ≤ η+s := by
      nlinarith only [hsqrt,hEsqrt,sq_nonneg (Real.sqrt s-Real.sqrt η),hη,hs]
    refine hScale.trans ?_
    calc
      _ ≤ v+v/c := add_le_add hηv hsv
      _ = _ := by ring
  have hRootScale :
      Real.sqrt s*(Real.sqrt N)⁻¹ = (Real.sqrt s*Real.sqrt η)/p := by
    unfold p
    rw [Real.sqrt_mul hN.le]
    field_simp [show Real.sqrt N ≠ 0 from (Real.sqrt_pos.2 hN).ne',
      show Real.sqrt η ≠ 0 from (Real.sqrt_pos.2 hη).ne']
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  have hDiag :
      (2*L)*(Real.sqrt s*(Real.sqrt N)⁻¹*Real.sqrt 2) ≤
        4*(1+1/c)*L^2*v/p := by
    rw [hRootScale]
    have hS : (Real.sqrt s*Real.sqrt η)/p ≤ ((1+1/c)*v)/p :=
      div_le_div_of_nonneg_right hRoot hp.le
    calc
      _ ≤ (2*L^2)*((((1+1/c)*v)/p)*2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLL (by norm_num))
          (mul_le_mul hS hs2 (Real.sqrt_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hQuad :
      200000*L^2*s*Real.sqrt (m/(N*η)) ≤ (200000*Real.sqrt T/c)*L^2*v/p := by
    have hQ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hBound (by positivity : 0 ≤ N*η))
    rw [Real.sqrt_div' T (mul_nonneg hN.le hη.le)] at hQ
    calc
      _ ≤ 200000*L^2*(v/c)*(Real.sqrt T/p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsv (by positivity)) hQ
          (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hRank : 2*s/(N*η) ≤ (2/c)*L^2*v/p := by
    have hp2 : p ≤ p^2 := by nlinarith only [hp1,sq_nonneg (p-1)]
    have hLL₁ : 1 ≤ L^2 := hL.trans hLL
    rw [← hpsq]
    calc
      _ ≤ 2*s/p := div_le_div_of_nonneg_left (by positivity) hp hp2
      _ ≤ (2*(v/c))/p := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsv (by norm_num)) hp.le
      _ = ((2/c)*v/p)*1 := by ring
      _ ≤ ((2/c)*v/p)*L^2 := mul_le_mul_of_nonneg_left hLL₁ (by positivity)
      _ = _ := by ring
  exact (add_le_add (add_le_add hDiag hQuad) hRank).trans_eq (by unfold C; ring)

end LevyProbe
