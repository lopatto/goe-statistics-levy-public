module

public import Gaussian.DiagonalCharacteristic
public import Gaussian.FreeCauchyPrimitive
import Mathlib.Analysis.Calculus.MeanValue

/-! Energy regularity of the finite free-convolution density from the characteristic slope. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

theorem freeBranchPoint_eq_diagonal_subordinatePoint {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {s E η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    freeBranchPoint (fun i => symmetricFill x i i) hs ((E : ℂ)+(η : ℂ)*Complex.I) =
      subordinatePoint x s E η := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let d := fun i => symmetricFill x i i
  let w := subordinatePoint x s E η
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  obtain ⟨hw, hm⟩ := stieltjesVector_diagonal_subordinatePoint hn x hDiag (E := E) hs.le hη
  have hz : 0 < z.im := by simpa [z, Complex.mul_im] using hη
  have hChar : characteristic d s w = z := by
    unfold characteristic
    rw [show stieltjesVector d w = freeStieltjes x s E η from hm]
    unfold w subordinatePoint z
    ring
  have hMem : w ∈ closedCharacteristicDomain d s :=
    mem_closedCharacteristicDomain_of_upper hs hw (hChar ▸ hz)
  exact characteristic_injOn d hs (freeBranchPoint_mem d hs z) hMem
    ((characteristic_freeBranchPoint d hs hz.le).trans hChar.symm)

/-- A positive real part of the characteristic slope bounds the physical
Stieltjes increment at the variance-time scale. -/
theorem norm_freeStieltjes_sub_le_of_characteristicSlope {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {s η a b c E E' : ℝ} (hs : 0 < s) (hη : 0 < η) (hc : 0 < c)
    (hSlope : ∀ u ∈ Icc a b, c ≤
      (characteristicSlope (fun i => symmetricFill x i i) s (subordinatePoint x s u η)).re)
    (hE : E ∈ Icc a b) (hE' : E' ∈ Icc a b) :
    ‖freeStieltjes x s E' η-freeStieltjes x s E η‖ ≤ ((c⁻¹+1)/s)*|E'-E| := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let d := fun i => symmetricFill x i i
  let Z (u : ℝ) := (u : ℂ)+(η : ℂ)*Complex.I
  let w (u : ℝ) := freeBranchPoint d hs (Z u)
  let branchSlope (u : ℝ) := characteristicSlope d s (w u)
  let g (z : ℂ) := (freeBranchPoint d hs z-z)/(s : ℂ)
  have hZ (u : ℝ) : 0 < (Z u).im := by simpa [Z, Complex.mul_im] using hη
  have hZD (u : ℝ) : HasDerivAt Z (1 : ℂ) u := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_id u)
    exact (h.add_const ((η : ℂ)*Complex.I))
  have hPoint (u : ℝ) : w u = subordinatePoint x s u η :=
    freeBranchPoint_eq_diagonal_subordinatePoint hn x hDiag hs hη
  have hG (u : ℝ) : HasDerivAt g (((branchSlope u)⁻¹-1)/(s : ℂ)) (Z u) := by
    have hwD : HasDerivAt (freeBranchPoint d hs) (branchSlope u)⁻¹ (Z u) := by
      simpa [w, branchSlope, characteristicSlope, div_eq_mul_inv, mul_assoc] using
        hasDerivAt_freeBranchPoint d hs (hZ u)
    exact (hwD.sub (hasDerivAt_id _)).div_const (s : ℂ)
  have hm (u : ℝ) : g (Z u) = freeStieltjes x s u η := by
    change (w u-Z u)/(s : ℂ) = _
    rw [hPoint, subordinatePoint]
    change (Z u+(s : ℂ)*freeStieltjes x s u η-Z u)/(s : ℂ) = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  have hDeriv (u : ℝ) := (hG u).comp u (hZD u)
  have hBound (u : ℝ) (hu : u ∈ Icc a b) : ‖((branchSlope u)⁻¹-1)/(s : ℂ)‖ ≤ (c⁻¹+1)/s := by
    rw [norm_div, Complex.norm_of_nonneg hs.le]
    apply div_le_div_of_nonneg_right _ hs.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, norm_one]
    have hcNorm : c ≤ ‖branchSlope u‖ := by
      refine (hSlope u hu).trans ?_
      rw [← hPoint]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    exact add_le_add (inv_anti₀ hc hcNorm) le_rfl
  have hMVT := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hDeriv u).hasDerivWithinAt)
    (fun u hu => by simpa only [mul_one] using hBound u hu) hE hE'
  change ‖g (Z E')-g (Z E)‖ ≤ ((c⁻¹+1)/s)*‖E'-E‖ at hMVT
  simpa only [hm, Real.norm_eq_abs] using hMVT

/-- `universalityperturbation2`: a uniform positive-height slope bound passes
through the actual real boundary and gives the `1/s` energy modulus of the density. -/
theorem abs_freeDensity_sub_le_of_characteristicSlope {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill x i j = 0)
    {s H a b c E E' : ℝ} (hs : 0 < s) (hH : 0 < H) (hc : 0 < c)
    (hSlope : ∀ u ∈ Icc a b, ∀ η ∈ Ioc 0 H, c ≤
      (characteristicSlope (fun i => symmetricFill x i i) s (subordinatePoint x s u η)).re)
    (hE : E ∈ Icc a b) (hE' : E' ∈ Icc a b) :
    |freeDensity x s E'-freeDensity x s E| ≤ ((c⁻¹+1)/(s*Real.pi))*|E'-E| := by
  let _ : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  have hLim := (finiteEmpirical_subordinationBoundary n x s hn hs).2.2
  apply le_of_tendsto (((hLim E').sub (hLim E)).abs)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds hH)] with η hη hηH
  have he := norm_freeStieltjes_sub_le_of_characteristicSlope hn x hDiag hs hη hc
    (fun u hu => hSlope u hu η ⟨hη, hηH.le⟩) hE hE'
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos, ← Complex.sub_im]
  refine (div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans he) Real.pi_pos.le).trans_eq ?_
  ring

end LevyProbe
