module

public import Gaussian.FreeDensityEnergySlope
public import Gaussian.FreeStieltjesTimeSlope

/-! Time variation of the real free-density boundary under positive characteristic slope. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

/-- The variance-time modulus of the finite upper-half-plane transform
passes to the real density at the same energy. -/
theorem abs_freeDensity_time_sub_le_of_characteristicSlope {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {s t E H b M : ℝ} (hs : 0 < s) (hst : s ≤ t) (hH : 0 < H) (hb : 0 < b) (hM : 0 ≤ M)
    (hBounds : ∀ u ∈ Icc s t, ∀ η ∈ Ioc 0 H,
      ‖freeStieltjes x u E η‖ ≤ M ∧
        b ≤ (characteristicSlope (fun i => symmetricFill x i i) u (subordinatePoint x u E η)).re) :
    |freeDensity x t E-freeDensity x s E| ≤ (M/(b*s*Real.pi))*(t-s) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  let d (i : Fin n) := symmetricFill x i i
  have ht : 0 < t := hs.trans_le hst
  have hLim (u : ℝ) (hu : 0 < u) := (finiteEmpirical_subordinationBoundary n x u hn hu).2.2 E
  apply le_of_tendsto (((hLim t ht).sub (hLim s hs)).abs)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds hH)] with η hη hηH
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  have hz : 0 < z.im := by simpa [z, Complex.mul_im] using hη
  have hw {u : ℝ} (hu : 0 < u) :
      timeFreeCharacteristic d (fun _ => z) u = subordinatePoint x u E η := by
    rw [timeFreeCharacteristic, dite_eq_left hu]
    exact freeBranchPoint_eq_diagonal_subordinatePoint hn x hDiag hu hη
  have hm {u : ℝ} (hu : 0 < u) :
      timeFreeStieltjes d (fun _ => z) u = freeStieltjes x u E η := by
    rw [timeFreeStieltjes, hw hu]
    exact (stieltjesVector_diagonal_subordinatePoint hn x hDiag hu.le hη).2
  have hEqSlope (u : ℝ) :
      1-(u : ℂ)*inversePoleProductAverage d (subordinatePoint x u E η) (subordinatePoint x u E η) =
        characteristicSlope d u (subordinatePoint x u E η) := by
    simp only [characteristicSlope, inversePoleProductAverage, pow_two, div_eq_mul_inv,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc]
  have hDom (u : ℝ) (hu : u ∈ Icc s t) :
      let w := timeFreeCharacteristic d (fun _ => z) u
      let m := timeFreeStieltjes d (fun _ => z) u
      ‖m‖ ≤ M ∧ b ≤ ((1 : ℂ)-(u : ℂ)*inversePoleProductAverage d w w).re := by
    dsimp only
    rw [hm (hs.trans_le hu.1), hw (hs.trans_le hu.1), hEqSlope]
    exact hBounds u hu η ⟨hη, hηH.le⟩
  have hNorm := norm_timeFreeStieltjes_sub_le_of_characteristicSlope d hz hs hst hb hM hDom
  rw [hm ht, hm hs] at hNorm
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, ← Complex.sub_im]
  refine (div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hNorm) Real.pi_pos.le).trans_eq ?_
  ring

end LevyProbe
