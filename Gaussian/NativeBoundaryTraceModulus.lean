module

public import Gaussian.FreeDensityEnergySlope
public import Gaussian.FiniteFreeRealTimeContinuity

/-! The stable native branch has its full complex modulus up to the real boundary. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

/-- The finite native complex trace converges to the exact real branch. -/
theorem tendsto_freeStieltjes_native_complex_boundary {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    Tendsto (fun η => freeStieltjes u s E η) (𝓝[>] (0 : ℝ))
      (𝓝 (finiteFreeRealStieltjes (eigenvalue u) s E)) := by
  intro hN
  let _ : Nonempty (Fin n) := hN
  let v := eigenvalue u
  let Z := fun η : ℝ => (E : ℂ)+(η : ℂ)*Complex.I
  let M := fun η : ℝ => stieltjesVector v (freeBranchPoint v hs (Z η))
  have hM : Continuous M := (continuous_stieltjesVector_freeBranchPoint v hs).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hZero : M 0 = finiteFreeRealStieltjes v s E := by
    unfold finiteFreeRealStieltjes M
    rw [finiteFreeRealBranch_of_pos v hs]
    simp only [Z,Complex.ofReal_zero,zero_mul,add_zero]
  rw [← hZero]
  have hT : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 (M 0)) := hM.continuousAt.continuousWithinAt
  refine hT.congr' ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with η hη
    let z : ClosedUpperHalfPlane := ⟨Z η,by simpa [ClosedUpperHalfPlane,Z,Complex.mul_im] using hη.le⟩
    let w := (characteristicHomeomorph v hs).symm z
    have hChar : characteristic v s (w : ℂ) = Z η := by
      rw [← characteristicHomeomorph_apply v hs]
      exact congrArg Subtype.val ((characteristicHomeomorph v hs).apply_symm_apply z)
    have hW : freeBranchPoint v hs (Z η) = (w : ℂ) := by
      have hZ : 0 ≤ (Z η).im := by simpa [Z,Complex.mul_im] using hη.le
      exact characteristic_injOn v hs (freeBranchPoint_mem v hs _) w.property
        ((characteristic_freeBranchPoint v hs hZ).trans hChar.symm)
    unfold M
    rw [hW]
    exact stieltjesOnClosedHalfPlane_eq_freeStieltjes hn u hs hη

/-- The same characteristic slope gives the vertical trace modulus at
any two nearby positive heights. -/
theorem norm_freeStieltjes_sub_height_le_of_characteristicSlope {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E H η ζ b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hη : 0 < η) (hζ : 0 < ζ) (hηH : η ≤ H) (hζH : ζ ≤ H)
    (hSlope : ∀ y ∈ Ioc (0 : ℝ) H, b ≤
      (characteristicSlope (fun i => symmetricFill u i i) s (subordinatePoint u s E y)).re) :
    ‖freeStieltjes u s E η-freeStieltjes u s E ζ‖ ≤ ((b⁻¹+1)/s)*|η-ζ| := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let d := fun i => symmetricFill u i i
  let Z := fun y : ℝ => (E : ℂ)+(y : ℂ)*Complex.I
  let w := fun y : ℝ => freeBranchPoint d hs (Z y)
  let slope := fun y : ℝ => characteristicSlope d s (w y)
  let G := fun z : ℂ => (freeBranchPoint d hs z-z)/(s : ℂ)
  let J := Icc (min η ζ) (max η ζ)
  have hWin : J ⊆ Ioc (0 : ℝ) H := fun y hy =>
    ⟨(lt_min hη hζ).trans_le hy.1,hy.2.trans (max_le hηH hζH)⟩
  have hZ (y : ℝ) (hy : y ∈ J) : 0 < (Z y).im := by simpa [Z,Complex.mul_im] using (hWin hy).1
  have hLift (y : ℝ) : HasDerivAt Z Complex.I y := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)
    simpa only [Z,id_eq,Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul]
      using (h.mul_const Complex.I).const_add (E : ℂ)
  have hPoint (y : ℝ) (hy : y ∈ J) : w y = subordinatePoint u s E y :=
    freeBranchPoint_eq_diagonal_subordinatePoint hn u hDiag hs (hWin hy).1
  have hD (y : ℝ) (hy : y ∈ J) :
      HasDerivWithinAt (G ∘ Z) (((slope y)⁻¹-1)/(s:ℂ)*Complex.I) J y := by
    have hG : HasDerivAt G (((slope y)⁻¹-1)/(s:ℂ)) (Z y) := by
      have hwD : HasDerivAt (freeBranchPoint d hs) (slope y)⁻¹ (Z y) := by
        simpa [slope,w,characteristicSlope,div_eq_mul_inv,mul_assoc] using
          hasDerivAt_freeBranchPoint d hs (hZ y hy)
      exact (hwD.sub (hasDerivAt_id _)).div_const (s : ℂ)
    exact ((hG.comp y (hLift y))).hasDerivWithinAt
  have hBnd (y : ℝ) (hy : y ∈ J) : ‖((slope y)⁻¹-1)/(s:ℂ)*Complex.I‖ ≤ (b⁻¹+1)/s := by
    rw [norm_mul,Complex.norm_I,mul_one,norm_div,Complex.norm_of_nonneg hs.le]
    apply div_le_div_of_nonneg_right _ hs.le
    have hLow : b ≤ ‖slope y‖ :=
      (show b ≤ (slope y).re by unfold slope; rw [hPoint y hy]; exact hSlope y (hWin hy)).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact (norm_sub_le _ _).trans (by rw [norm_inv,norm_one]; exact add_le_add (inv_anti₀ hb hLow) le_rfl)
  have hM (y : ℝ) (hy : y ∈ J) : G (Z y) = freeStieltjes u s E y := by
    change (w y-Z y)/(s : ℂ) = _
    rw [hPoint y hy,subordinatePoint]
    change (Z y+(s : ℂ)*freeStieltjes u s E y-Z y)/(s : ℂ) = _
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  have hηJ : η ∈ J := ⟨min_le_left _ _,le_max_left _ _⟩
  have hζJ : ζ ∈ J := ⟨min_le_right _ _,le_max_right _ _⟩
  have hRes := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hD hBnd hζJ hηJ
  simpa only [Function.comp_apply,hM η hηJ,hM ζ hζJ,Real.norm_eq_abs] using hRes

/-- The full complex modulus reaches the real endpoint. This controls
both the inverse-height regularization and the center's spatial shift. -/
theorem nativeBoundaryTrace_spatial_and_height_modulus {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s H b L R : ℝ} (hs : 0 < s) (hH : 0 < H) (hb : 0 < b)
    (hSlope : ∀ E ∈ Icc L R, ∀ η ∈ Ioc (0 : ℝ) H, b ≤
      (characteristicSlope (fun i => symmetricFill u i i) s (subordinatePoint u s E η)).re) :
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let m := finiteFreeRealStieltjes (eigenvalue u) s
    (∀ E ∈ Icc L R, ∀ η ∈ Ioc (0 : ℝ) H, ‖freeStieltjes u s E η-m E‖ ≤ ((b⁻¹+1)/s)*η) ∧
    ∀ E ∈ Icc L R, ∀ E' ∈ Icc L R, ‖m E'-m E‖ ≤ ((b⁻¹+1)/s)*|E'-E| := by
  intro hN m
  let _ : Nonempty (Fin n) := hN
  let _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  constructor
  · intro E hE η hη
    have hLim := tendsto_freeStieltjes_native_complex_boundary hn u hs E
    apply le_of_tendsto ((tendsto_const_nhds.sub hLim).norm)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hη.1)] with ζ hζ hζ'
    have hB := norm_freeStieltjes_sub_height_le_of_characteristicSlope hn u hDiag hs hb hη.1 hζ
      hη.2 (hζ'.le.trans hη.2) (hSlope E hE)
    rw [abs_of_nonneg (sub_nonneg.mpr hζ'.le)] at hB
    exact hB.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hζ.le) (by positivity))
  · intro E hE E' hE'
    have hLim := (tendsto_freeStieltjes_native_complex_boundary hn u hs E').sub
      (tendsto_freeStieltjes_native_complex_boundary hn u hs E)
    apply le_of_tendsto hLim.norm
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hH)] with η hη hηH
    exact norm_freeStieltjes_sub_le_of_characteristicSlope hn u hDiag hs hη hb
      (fun e he => hSlope e he η ⟨hη,hηH.le⟩) hE hE'

end LevyProbe
