module

public import EntryLaw.SmallAlphaGaussianExponent
public import EntryLaw.SmallAlphaProfileTransfer
public import Limiting.AngularOperatorContracts

/-! Applying positive-domain transform regularity on the actual Gaussian product. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The finite-dimensional expected angular diagonal profile. -/
def smallAlphaGammaProfile {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    AngularProfilePair :=
  Real.Gamma (1-α/2) • ∫ x, cavityAngularPower (half_pos hα.1) (by linarith [hα.2]) hs
    (rotatedDiagonalResolvent x j E η hη) ∂removedLawAtCutoff p law n

theorem smallAlphaGammaProfile_mem_graph {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    smallAlphaGammaProfile hα hs.1 p law j E η hη ∈ angularWeightedGraphSpace
      (show 1-α/2+s < 1 by linarith [hs.2]) := by
  let r := 1-α/2+s
  have hr : 0 < r := by dsimp only [r]; linarith [hα.2,hs.1]
  have hr₁ : r < 1 := by dsimp only [r]; linarith [hs.2]
  have hS : 0 < r+α/2-1 := by dsimp only [r]; linarith [hs.1]
  have hβ₁ : α/2 < 1 := by linarith [hα.2]
  unfold smallAlphaGammaProfile
  rw [← ofReal_smul_angularProfilePair]
  refine Submodule.smul_mem _ _ (integral_mem_angularWeightedGraphSpace
    (integrable_cavityAngularPower_diagonal (half_pos hα.1) hβ₁ hs.1 (removedLawAtCutoff p law n) j E η hη) hr₁ ?_)
  exact ae_of_all _ fun x => angularWeightedProfilePair_mem_graph (half_pos hα.1) hβ₁ hr hr₁ hS _

/-- Concentration plus bounded positive-domain regularity gives the expected
transform approximation on the same actual minor and Gaussian product. -/
theorem eventually_gaussianAngularTransform_near_gamma {α s ε k B : ℝ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : 0 < ε) (hk : 0 ≤ k) (hB : 0 ≤ B)
    (p : RemovalCutoff α) (law : EntryLaw α) (U : ℂ → AngularProfilePair → V)
    (hU : UniformPositiveAngularLipschitz (show 1-α/2+s < 1 by linarith [hs.2]) ε U)
    (W : ∀ {n : ℕ} (i : Fin n) (_E η : ℝ), 0 < η → (({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) → V)
    (hWI : ∀ {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η),
      Integrable (W i E η hη) ((Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)).prod (removedLawAtCutoff p law n)))
    (hWCap : ∀ {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) gx, ‖W i E η hη gx‖ ≤ B*η^(-k))
    (hWEq : ∀ {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η) gx,
      let Z := gaussianAngularMinorProfile hα hs.1 gx.2 i E η hη gx.1
      (∀ a : AngularSegment, 0 < (Z.1 a).re) → W i E η hη gx = U ((E : ℂ)+(η : ℂ)*Complex.I) Z) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (i j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let G := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      ‖(∫ gx, W i E η hη gx ∂G.prod Q)-U ((E : ℂ)+(η : ℂ)*Complex.I) γ‖ ≤
        M*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2)) := by
  obtain ⟨C,d,K,hC,hd,hK,hGood⟩ := eventually_gaussianAngularMinor_good hα hs.1 hs.2 hε p law
  obtain ⟨L,hL,hLip⟩ := hU d (K+d) hd (add_pos hK hd)
  obtain ⟨M,hM,hRate⟩ := eventually_norm_integral_sub_const_le_angularScale hα.1 hs hε hC hL hB hk
  refine ⟨M,hM,?_⟩
  filter_upwards [hGood,hRate] with n hGood hRate
  intro i j E η hη hZ hHeight G Q hLow hUp γ
  let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
  let e := C*(Real.log n)^s/((n : ℝ)^(s/2)*η^(α/2))
  let Z (gx : ({j : Fin n // j ≠ i} → ℝ) × UpperEntries n) := gaussianAngularMinorProfile hα hs.1 gx.2 i E η hη gx.1
  let D := {gx | e ≤ ‖Z gx-γ‖}
  have hIm : z.im = η := by simp [z,Complex.mul_im]
  have hz : 0 < z.im := hIm ▸ hη
  have hHt : η ≤ ε⁻¹ := (hIm ▸ Complex.im_le_norm z).trans hZ
  obtain ⟨hNorm,hLower,hTail,hPt⟩ := hGood i j E η hη hHeight hLow hUp
  have hDM : MeasurableSet D := measurableSet_le measurable_const
    ((stronglyMeasurable_gaussianAngularMinorProfile hα hs.1 i E η hη).sub stronglyMeasurable_const).norm.measurable
  have hI : Integrable (W i E η hη) (G.prod Q) := hWI i E η hη
  refine hRate η hη hHt hHeight (G.prod Q) hI hDM hTail (U z γ) ?_ (hWCap i E η hη)
  intro gx hx
  have hNear : ‖Z gx-γ‖ < e := lt_of_not_ge hx
  obtain ⟨hBound,hPos⟩ := hPt gx hNear
  have hPosγ (a : AngularSegment) : d ≤ (γ.1 a).re := (by linarith : d ≤ 2*d).trans (hLower a)
  have hγGraph := smallAlphaGammaProfile_mem_graph hα hs p law j E η hη
  have hZGraph := gaussianAngularMinorProfile_mem_graph hα hs i E η hη gx.2 gx.1
  rw [hWEq i E η hη gx (fun a => hd.trans_le (hPos a))]
  refine (hLip z hz hZ (Z gx) γ hZGraph hγGraph hBound (hNorm.trans (le_add_of_nonneg_right hd.le))
    hPos hPosγ).trans (mul_le_mul_of_nonneg_left hNear.le hL)

end LevyProbe
