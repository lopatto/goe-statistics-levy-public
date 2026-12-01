module

public import Gaussian.LSYDeformedNativeSolvedT2Rate
public import Gaussian.DeformedShiftT2NativeHeightRemoval
public import Gaussian.DeformedShiftT2CentralWickArea
public import Gaussian.DeformedShiftT2AreaDecomposition
public import Gaussian.DeformedShiftT2SolvedAreaReduction
public import Gaussian.ShiftHelfferStableAreaDifferences
import Gaussian.DeformedShiftStableCentralArea
import Gaussian.LSYDeformedActualCentralAreas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual native solved second covariance at the original contour clocks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The exact signed near and outgoing regions and the three central
second-covariance errors give a power rate against the reference Wick area. -/
theorem lsyDeformedNativeSolvedT2AreaRate
    {A ω₀ ω₁ : ℝ} (hA : 1 < A) (hω₀ : ω₀ ≤ 1) (hω : 0 < ω₁)
    (hSep : ω₁ < ω₀/3) : LSYDeformedNativeSolvedT2AreaRate A ω₀ ω₁ := by
  unfold LSYDeformedNativeSolvedT2AreaRate
  intro εa ωℓ α δ ρ B hB
  let P := A+B+3
  have hP : 1 ≤ P := by unfold P; linarith only [hA,hB]
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hω₃ : 9*ω₁/5 < 1 := by linarith only [hω₀,hSep]
  have hδ₄ : δ < 1/4 := by dsimp only [δ]; linarith only [hω₃]
  have hα : 0 < α := by
    dsimp only [α,εa]
    exact div_pos (lt_min (by positivity) (by linarith only [hω,hSep])) (by norm_num)
  have hJump : ω₁ < ωℓ := by dsimp only [ωℓ,α] at *; linarith only [hα]
  have hGap : ω₁+α < 9*ω₁/5 := by
    have h := min_le_left (ω₁/120) ((ω₀/2-ω₁)/64)
    change εa ≤ ω₁/120 at h
    dsimp only [α]
    linarith only [h,hω]
  have hReserve : 5*δ+δ < ω₁/10 := by dsimp only [δ]; linarith only [hω]
  have hξ : 5*δ ≤ ω₁ := by dsimp only [δ]; linarith only [hω]
  have hNear : 5*δ+δ+δ+(9*ω₁/5)/2 < ω₁ := by dsimp only [δ]; linarith only [hω]
  have hFar : δ+δ < (1-9*ω₁/5)/2 := by dsimp only [δ]; linarith only [hω₀,hSep]
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [Real.toNNReal_pos,semicircleDensity_zero]; positivity
  obtain ⟨C₁,hC₁,c₁,hc₁,hHeight⟩ := exists_eventually_lsy_deformed_native_T2_height_removal
    hδ hδ₄ hB hP hω hα.le hJump hGap hω₃ hξ (by linarith only [hδ]) hNear hFar hρ
  obtain ⟨c₂,hc₂,hDeletion⟩ := exists_eventually_lsy_deformed_native_raised_areas
    hδ hω hα.le hJump hGap hω₃ hδ.le hReserve hB hρ
  obtain ⟨Btest,hBtest,V,hV,hData⟩ := exists_eventually_lsy_deformed_raised_contour_test_data
    hδ hω hα.le hJump hGap hω₃ hδ.le hReserve hB hρ
  obtain ⟨C₃,hC₃,c₃,hc₃,hWick⟩ := exists_eventually_deformedShiftT2_native_wick_areas_le hω hω₃ hB hBtest hV
  have hStability := eventually_deformedShift_central_area_stability_nonzero hδ hδ₄ hB
  let c := min c₁ (min c₂ c₃)
  refine ⟨C₁+1+1+2*C₃,by positivity,c,lt_min hc₁ (lt_min hc₂ hc₃),?_⟩
  filter_upwards [hHeight,hDeletion,hData,hWick,hStability,eventually_gt_atTop (0:ℕ)]
    with n hHeight hDeletion hData hWick hStability hn
  intro N M compression t q cutoff r R f χ η₀ u r₀ hr₀ hr₁ hη hWin hReg htLo htHi hu s hs h D μ ψ
  let ε := N^(5*δ-1)
  let S := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  let T := {z : ℂ | z.im ≠ 0}
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let g := Complex.I*(s:ℂ)/(2*(Real.pi:ℂ))
  let G := deformedShiftT2OffRealSolved u t f s (uncurry (helfferDbarTwice f χ)) D
  let K := deformedShiftT2SolvedInnerKernel u t f s
  let L := deformedShiftT2DeletionKernel u t f s
  let W := deformedShiftT2WickRemainderFilled u t f s
  let E := deformedShiftT2ExpectedWick u t f s
  let J (x y : ℂ) := deformedShiftT2ReferenceWick u t x y ψ
  let area := deformedShiftVarianceContourAreaPair f f χ D D
  obtain ⟨hN₁,hFloor₀,hFloor,hεq,hQt,hTh,hTest⟩ := hData
  obtain ⟨_,_,_,hReg',hf,hχ,hEven,_,ha,hb,hFlat,hFlat',hL₁,hL₂,hPhase⟩ :=
    hTest u r₀ P hr₀ hr₁ hP hReg htHi hu
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hε : 0 < ε := hFloor₀.trans_le hFloor
  have ht : 0 < t := hε.trans_le (hεq.trans hQt)
  have hR : 0 < R := Real.rpow_pos_of_pos hN _
  have hfS : HasCompactSupport f := (hasCompactSupport_scaledShiftCutoff hR).mul_right
  have hχS : HasCompactSupport χ := hasCompactSupport_scaledShiftCutoff hR
  have hFlatR (y : ℝ) (hy : y ∈ Ioo (-R) R) : χ y = 1 :=
    (eventuallyEq_one_scaledShiftCutoff hR (abs_lt.mpr hy)).eq_of_nhds
  have hNM : N ≤ M := by unfold N M; exact_mod_cast (show n ≤ 2*n-1 by omega)
  have hM₂ : M ≤ 2*N := by unfold N M; exact_mod_cast (show 2*n-1 ≤ 2*n by omega)
  have hqLo : N^(ω₁-1) ≤ (q:ℝ) := by
    have he : (q:ℝ)=M^(ω₁-1)/(N/M) := Real.coe_toNNReal _ (by positivity)
    rw [he]
    exact (lsy_native_preimage_padded_power_bounds hN hNM hM₂ hω.le).1
  have hStableD : ∀ p ∈ D, 1-deformedShiftExpectedSchurResponse u t (z p) ≠ 0 := by
    intro p hp
    apply hStability u 0 r₀ η₀ t ε hr₀ hr₁ hη hWin hReg' htLo htHi hu hFloor p
    exact ⟨by simpa only [zero_sub,zero_add] using hp.1, hp.2⟩
  have hStable (w : ℂ) (hw : w.re ∈ Icc (-(r₀/4)) (r₀/4)) (ha : |w.im| ∈ Icc ε h) :
      1-deformedShiftExpectedSchurResponse u t w ≠ 0 := by
    have hz : z (w.re,w.im) = w := Complex.re_add_im w
    rw [← hz]
    exact hStableD (w.re,w.im) ⟨hw,ha.1,ha.2⟩
  have hNReal (p : ℝ × ℝ) (hp : p ∈ D) : (z p).im ≠ 0 := by
    have hIm : (z p).im = p.2 := by simp [z,Complex.mul_im]
    rw [hIm]
    exact abs_pos.mp (hε.trans_le hp.2.1)
  have hS : MapsTo z D S := fun p hp => ⟨hNReal p hp,hStableD p hp⟩
  have hT : MapsTo z D T := fun p hp => hNReal p hp
  have hD : IsCompact D := by
    have hEq : D = deformedShiftVarianceContourStrip (-(r₀/4)) (r₀/4) ε h true ∪
        deformedShiftVarianceContourStrip (-(r₀/4)) (r₀/4) ε h false := by
      ext p
      exact (mem_deformedShiftVarianceContourStrip_union_iff hε p).symm
    rw [hEq]
    exact (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _).union
      (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _)
  have hLT : ContinuousOn (uncurry L) (S ×ˢ T) :=
    (differentiableOn_deformedShiftT2DeletionKernel u hu ht.le hf.continuous.measurable s).continuousOn.mono
      (fun _ hp => ⟨hp.1.1,hp.2,hp.1.2⟩)
  have hWT : ContinuousOn (uncurry W) (S ×ˢ T) :=
    (differentiableOn_deformedShiftT2WickRemainderFilled hn u hu ht hf.continuous.measurable s).continuousOn.mono
      (fun _ hp => ⟨hp.1.1,hp.2,hp.1.2⟩)
  have hET : ContinuousOn (uncurry E) (S ×ˢ T) :=
    (differentiableOn_deformedShiftT2ExpectedWick hn u hu ht f s).continuousOn.mono
      (fun _ hp => ⟨hp.1.1,hp.2,hp.1.2⟩)
  have hJT : ContinuousOn (uncurry J) (S ×ˢ T) :=
    (differentiableOn_deformedShiftT2ReferenceWick hn u hu ht ψ).continuousOn.mono
      (fun _ hp => ⟨hp.1.1,hp.2⟩)
  have hPoint (x y : ℂ) : K x y = L x y+W x y+E x y :=
    deformedShiftT2SolvedInnerKernel_eq_remainders u t f s x y
  have hSplit : area K-area J = area L+area W+area (fun x y => E x y-J x y) :=
    deformedShiftVarianceContourAreaPair_sub_eq_three_of_mapsTo hf hf hχ hD hD hS hT
      hLT hWT hET hJT (fun x _ y _ => hPoint x y)
  have hTrimScalar : ((s:ℂ)*Complex.I/(Complex.ofReal (2*Real.pi))) = g := by
    unfold g
    push_cast
    rw [mul_comm (s:ℂ) Complex.I]
  have hTrim : ‖∫ p in D, helfferDbarTwice f χ p.1 p.2*
        (deformedShiftT2SolvedFullArea u t f χ s (z p)-g*G (z p))‖ ≤ (C₁+1)*N^(-c₁) := by
    have h := (hHeight u r₀ η₀ hr₀ hr₁ hη hWin hReg htLo htHi hu s hs).2.2
    rw [hTrimScalar] at h
    exact h
  have hDel : ‖g*area L‖ ≤ N^(-c₂) :=
    (hDeletion.2.2.2.2 u r₀ P hr₀ hr₁ hP hReg htHi hu s hs).2
  have hW : ‖g*area W‖ ≤ C₃*N^(-c₃) ∧ ‖g*area (fun x y => E x y-J x y)‖ ≤ C₃*N^(-c₃) :=
    hWick u r₀ η₀ q hr₀ hr₁ hη hWin hReg' htLo htHi hu hFloor hεq hQt hTh hqLo
      hf hχ hEven hfS ha hb hFlat hFlat' hL₁ hL₂ hPhase s hs
  have hArea : ‖g*(area K-area J)‖ ≤ N^(-c₂)+(2*C₃)*N^(-c₃) := by
    rw [hSplit,mul_add,mul_add]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hDel hW.1)) hW.2)).trans_eq
      (by ring)
  have hReduce := norm_deformedShiftT2SolvedFullArea_sub_reference_le u hu ht.le hf hχ hfS hχS
    hR hFlatR hEven hε hStable s J
  have hCombined : ‖(∫ p in D, helfferDbarTwice f χ p.1 p.2*
        deformedShiftT2SolvedFullArea u t f χ s (z p))-g*area J‖ ≤
      (C₁+1)*N^(-c₁)+(N^(-c₂)+(2*C₃)*N^(-c₃)) :=
    hReduce.trans (add_le_add hTrim hArea)
  apply hCombined.trans
  have hPow (d : ℝ) (hd : c ≤ d) : N^(-d) ≤ N^(-c) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hd)
  have hp₁ := mul_le_mul_of_nonneg_left (hPow c₁ (min_le_left _ _)) (by positivity : 0 ≤ C₁+1)
  have hp₂ := hPow c₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hp₃ := mul_le_mul_of_nonneg_left (hPow c₃ ((min_le_right _ _).trans (min_le_right _ _)))
    (by positivity : 0 ≤ 2*C₃)
  calc
    _ ≤ (C₁+1)*N^(-c)+(N^(-c)+(2*C₃)*N^(-c)) := add_le_add hp₁ (add_le_add hp₂ hp₃)
    _ = _ := by ring

end LevyProbe
