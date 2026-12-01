module

public import Gaussian.DiagonalTraceResidual
public import Gaussian.DiagonalCharacteristic
public import Gaussian.CharacteristicResidual

/-! The stable finite theory at a single spectral parameter. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- Each physical inverse denominator has imaginary part equal to its inverse-square
mass multiplied by the characteristic height. -/
theorem inversePole_im_eq_height_mul_normSq {J : Type*} [Fintype J]
    (d : J → ℝ) (w : ℂ) (j : J) :
    (inversePole d w j).im = w.im*Complex.normSq (inversePole d w j) := by
  simp [inversePole,Complex.inv_im,map_inv₀,div_eq_mul_inv]

/-- If the actual trace is in the fixed stable neighborhood and the diagonal
Schur errors are controlled at a height, the trace and all diagonal entries
satisfy relative quantitative error bounds there. -/
theorem deformedDiagonal_step_of_near {n : ℕ} (hn : 0 < n) (u y : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η c A b B : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hc : 0 < c) (hb : 0 < b) (hB : 0 ≤ B) :
    let d := fun i => symmetricFill u i i
    let m₀ := freeStieltjes u s E η
    let w₀ := subordinatePoint u s E η
    let m := traceResolvent y E η
    c ≤ m₀.im → m₀.im ≤ A → characteristicMass d s w₀ ≤ 1 →
    b ≤ (characteristicSlope d s w₀).re →
    ‖m-m₀‖ ≤ min (c/4) (b*c/4) →
    B ≤ w₀.im/4 → (∀ i, ‖deformedDiagonalSchurError u y s i E η‖ ≤ B) →
    ‖m-m₀‖ ≤ (8*A/b)*(B/w₀.im) ∧
    ∀ i, ‖diagonalResolvent y i E η-inversePole d w₀ i‖ ≤
      (2*(8*A/(b*c)+1))*(B/w₀.im)*(inversePole d w₀ i).im := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro d m₀ w₀ m hLow hUp hMass hSlope hNear hSmall hErr
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  let w := z+(s : ℂ)*m
  obtain ⟨hv,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs.le hη
  have hHeight : c*s ≤ w₀.im := by
    change c*s ≤ (subordinatePoint u s E η).im
    rw [subordinatePoint_im]
    have h := mul_le_mul_of_nonneg_left hLow hs.le
    linarith only [hη,h]
  have hA : 0 < A := hc.trans_le (hLow.trans hUp)
  have hW : w₀ = z+(s : ℂ)*m₀ := rfl
  have hShift : ‖w-w₀‖ = s*‖m-m₀‖ := by
    rw [hW,show w-(z+(s : ℂ)*m₀) = (s : ℂ)*(m-m₀) by unfold w; ring,
      norm_mul,Complex.norm_of_nonneg hs.le]
  have hClose : ‖w-w₀‖ ≤ w₀.im/4 := by
    rw [hShift]
    have h := mul_le_mul_of_nonneg_left (hNear.trans (min_le_left _ _)) hs.le
    nlinarith only [hHeight,h]
  have hNear' : ‖m-m₀‖ ≤ min (c/2) (b*c/4) :=
    hNear.trans (min_le_min (by linarith only [hc]) le_rfl)
  obtain ⟨hResidual,hDiagonal⟩ := deformedDiagonalTraceResidual_le_average hn u y hη w₀ hv
    hClose (fun i => (hErr i).trans hSmall) hErr
  have hMean : (∑ i, Complex.normSq (inversePole d w₀ i))/(n : ℝ) ≤ A/w₀.im := by
    apply (le_div_iff₀ hv).2
    have hEq : (∑ i, Complex.normSq (inversePole d w₀ i))/(n : ℝ)*w₀.im =
        (stieltjesVector d w₀).im := by
      rw [stieltjesVector_im,Fintype.card_fin]
      simp_rw [inversePole,map_inv₀,div_eq_mul_inv,← Finset.mul_sum]
      ring
    rw [hEq,show stieltjesVector d w₀ = m₀ from hFix]
    exact hUp
  have hR : ‖m-stieltjesVector d w‖ ≤ 4*B*(A/w₀.im) := by
    refine hResidual.trans ?_
    calc
      _ = (4*B)*((∑ i, Complex.normSq (inversePole d w₀ i))/(n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMean (by positivity)
  have hTrace : ‖m-m₀‖ ≤ (8*A/b)*(B/w₀.im) := by
    have h := norm_sub_le_stieltjesResidual_of_slope d hs hv hW hFix hMass hc hb
      hHeight hSlope hNear'
    exact h.trans ((mul_le_mul_of_nonneg_left hR (by positivity)).trans_eq (by ring))
  refine ⟨hTrace,fun i => (hDiagonal i).trans ?_⟩
  have hsv : s/w₀.im ≤ 1/c := by
    rw [div_le_div_iff₀ hv hc]
    simpa only [one_mul,mul_one,mul_comm] using hHeight
  have hS : ‖w-w₀‖ ≤ (8*A/(b*c))*B := by
    rw [hShift]
    calc
      _ ≤ s*((8*A/b)*(B/w₀.im)) := mul_le_mul_of_nonneg_left hTrace hs.le
      _ = (8*A/b)*B*(s/w₀.im) := by ring
      _ ≤ (8*A/b)*B*(1/c) := mul_le_mul_of_nonneg_left hsv (by positivity)
      _ = _ := by ring
  rw [inversePole_im_eq_height_mul_normSq]
  calc
    _ ≤ 2*((8*A/(b*c))*B+B)*Complex.normSq (inversePole d w₀ i) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hS (hErr i)) (by norm_num))
        (Complex.normSq_nonneg _)
    _ = (2*(8*A/(b*c)+1))*(B/w₀.im*w₀.im)*Complex.normSq (inversePole d w₀ i) := by
      rw [div_mul_cancel₀ _ (show w₀.im ≠ 0 from hv.ne')]
      ring
    _ = _ := by ring

end LevyProbe
