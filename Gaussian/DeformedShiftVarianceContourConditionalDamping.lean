module

public import Gaussian.DeformedShiftVarianceContourCharacteristicDamping
public import Gaussian.DeformedShiftVarianceContourPaddedClock
public import Gaussian.LSYDeformedRawDamping

/-! The integrated stochastic residual supplies the regular-seed hypothesis
for the exact, uncompactified Appendix C native shift.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The exact regular seed used by the conditional Gaussian split has
height `N^(4δ-1)`. Its characteristic residual suffices for the original
uncompactified native law. -/
theorem exists_eventually_lsy_deformedRaw_damping_of_areaResidual_at_seed_height
    {d δ τ ω₀ ω₃ ω₁ ωℓ α ξ σ A D : ℝ} (hδ : 0 < δ) (hδd : δ < d) (hδ₄ : δ < 1/4)
    (hτ : 0 < τ) (hGap₀ : ω₃ < ω₀) (hLowPower : 5*δ < ω₃)
    (hA : 1 < A) (hD : 0 ≤ D) (hω₁ : 0 < ω₁) (hα : 0 < α) (hJump : ω₁ < ωℓ)
    (hGap : ω₁+α < ω₃) (hω₃ : ω₃ < 1) (hHeight : ξ+ω₃ ≤ 2*ω₁)
    {density : ℝ≥0} (hρ : 0 < density) :
    let M (n : ℕ) := ((2*n-1:ℕ):ℝ)
    let compression (n : ℕ) := (n:ℝ)/M n
    let time (n : ℕ) := Real.toNNReal (M n^(ω₁-1)/compression n)
    let cutoff (n : ℕ) := Real.toNNReal (M n^ωℓ/((n:ℝ)*(density:ℝ)))
    let r (n : ℕ) := M n^(ω₁+α-1)/compression n
    (∀ B > (1:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₃ := N^(ω₃-1)
      let ε := N^(ξ-1)
      let R := N^(A+B+3)
      let f := deformedShiftGrowingRawHeatProfileTest (time n) density (cutoff n) (r n) R
      let χ := scaledShiftCutoff R
      let η₀ := N^(4*δ-1)
      ∀ (u : UpperEntries n) (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 →
        N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 10 B →
        N^δ*η₀ ≤ t₃ → t₃ ≤ N^(-δ)*r₀^2 →
        (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        ∀ x : ℝ, |x| ≤ N^σ → ‖deformedShiftCharacteristicAreaResidual u t₃ f χ ε x‖ ≤ C*N^(-c)) →
    ∃ cV > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let g₀ := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      ∀ (u : UpperEntries n) (G g s : ℝ), 0 < G → G ≤ 1 → N^(d-1) ≤ g →
        N^d*g ≤ s → s ≤ N^(-d)*G^2 → τ*N^(ω₀-1) ≤ s →
        RegularAt u 0 G g 10 A → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        ∀ a x : ℝ, |x| ≤ N^σ →
          ‖charFun ((gaussianFrom u s).map (fun w => shiftSpectralStatistic g₀ w-a)) x‖ ≤
            N^(-(cV/2)*x^2)+|x| *(C*N^(-c)/(2*Real.pi))+3*N^(-D) := by
  intro M compression time cutoff r hResidual
  obtain ⟨B,hB,hRaw⟩ := exists_eventually_lsy_deformedRaw_damping hδ hδd hδ₄ hτ hGap₀ hLowPower hA hD
  obtain ⟨C,hC,c,hc,hRes⟩ := hResidual B hB
  let R (n : ℕ) := (n:ℝ)^(A+B+3)
  have hRadius : ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^B ≤ R n := by
    filter_upwards [eventually_gt_atTop (0:ℕ),
      eventually_shortRangeConstant_le_nat_rpow 4 (show 0 < A+3 by linarith only [hA])]
      with n hn hN
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have h := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hn'.le B)
    rw [← Real.rpow_add hn',show A+3+B=A+B+3 by ring] at h
    exact h
  obtain ⟨cV,hcV,hVariance⟩ := eventually_log_le_deformedShiftVarianceContourHeatVariance_padded_clock
    hδ hB hω₁ hα hJump hGap hω₃ hHeight hρ R hRadius
  have hξ : ξ ≤ ω₁ := by linarith only [hHeight,hGap,hα]
  have hProfile := eventually_lsy_nativePreimage_profile_scales hω₁ hα.le hJump hGap hω₃ hξ hρ 1 zero_lt_one
  obtain ⟨L,hL,hTest⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  have hρReal : 0 < (density:ℝ) := hρ
  have hRlimit : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by linarith only [hA,hB] : 0 < A+B+3)).comp tendsto_natCast_atTop_atTop
  refine ⟨cV,hcV,C,hC,c,hc,?_⟩
  filter_upwards [hRaw,hRes,hVariance,hProfile,eventually_gt_atTop (0:ℕ),
    hRlimit.eventually_ge_atTop (density:ℝ)⁻¹] with n hRaw hRes hVariance hProfile hn hRlower
  intro N g₀ u G g s hG hG₁ hg hsLo hsHi hsClock hReg hu a x hx
  let t₃ := N^(ω₃-1)
  let ε := N^(ξ-1)
  let low := N^(4*δ-1)
  let F := deformedShiftGrowingRawHeatProfileTest (time n) density (cutoff n) (r n) (R n)
  let χ := scaledShiftCutoff (R n)
  let E := C*N^(-c)
  let damp := N^(-(cV/2)*x^2)+|x| *(E/(2*Real.pi))
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ht₃ : 0 < t₃ := Real.rpow_pos_of_pos hN _
  have hR : 0 < R n := Real.rpow_pos_of_pos hN _
  have hρR : 1 ≤ (density:ℝ)*R n := by
    have h := mul_le_mul_of_nonneg_left hRlower hρReal.le
    rwa [mul_inv_cancel₀ hρReal.ne'] at h
  obtain ⟨ht,hTime₁,hCut,htr,_,_,_,_,hε,_,_,_⟩ := hProfile
  have hc0 : 0 < cutoff n := ht.trans_le hCut
  have hF : ContDiff ℝ 2 F :=
    (hTest (time n) (cutoff n) (r n) (R n) ht hTime₁ hCut htr hR hρR).1.of_le (by simp)
  have hDamp : 0 ≤ damp := by unfold damp E; positivity
  change ‖charFun ((gaussianFrom u s).map (fun w => shiftSpectralStatistic g₀ w-a)) x‖ ≤ damp+3*N^(-D)
  apply hRaw u G g s hG hG₁ hg hsLo hsHi hsClock hReg hu ht hρ hc0 (r n) a x damp hDamp
  intro v hv hDiag hLow hWall htLo htHi
  have hr₀ : 0 < G/2 := half_pos hG
  have hr₁ : G/2 ≤ 1 := by linarith only [hG₁]
  have hv' : RegularAt v 0 (G/2) low 1 B := by
    refine ⟨hv.1,hv.2.1,?_⟩
    intro E η hη
    exact hv.2.2 E η ⟨hη.1,hη.2.1,hη.2.2.1,hη.2.2.2.trans (by norm_num)⟩
  have hLower := hVariance v (G/2) low hr₀ hr₁ hLow hWall hv' htLo htHi hDiag
  have hNonneg : 0 ≤ cV*Real.log N := mul_nonneg hcV.le (Real.log_nonneg hN₁)
  have h := norm_charFun_gaussianFrom_centeredGrowing_le_of_areaResidual hn v ht₃
    (time n) density (cutoff n) (r n) hR hε hF hNonneg hx hLower
    (hRes v (G/2) hr₀ hr₁ hLow hWall hv htLo htHi hDiag)
  have hExp : Real.exp (-(cV*Real.log N*x^2/2)) = N^(-(cV/2)*x^2) := by
    rw [Real.rpow_def_of_pos hN]
    congr 1
    ring
  let μ := gaussianFrom v t₃
  change ‖charFun (μ.map (centeredShiftSpectralStatistic μ F)) x‖ ≤ damp
  change ‖charFun (μ.map (centeredShiftSpectralStatistic μ F)) x‖ ≤
    Real.exp (-(cV*Real.log N*x^2/2))+|x| *(E/(2*Real.pi)) at h
  rw [hExp] at h
  exact h

/-- A residual bound over the entire allowed height interval supplies
the same conditional damping at the selected seed. -/
theorem exists_eventually_lsy_deformedRaw_damping_of_areaResidual
    {d δ τ ω₀ ω₃ ω₁ ωℓ α ξ σ A D : ℝ} (hδ : 0 < δ) (hδd : δ < d) (hδ₄ : δ < 1/4)
    (hτ : 0 < τ) (hGap₀ : ω₃ < ω₀) (hLowPower : 5*δ < ω₃)
    (hA : 1 < A) (hD : 0 ≤ D) (hω₁ : 0 < ω₁) (hα : 0 < α) (hJump : ω₁ < ωℓ)
    (hGap : ω₁+α < ω₃) (hω₃ : ω₃ < 1) (hHeight : ξ+ω₃ ≤ 2*ω₁)
    {density : ℝ≥0} (hρ : 0 < density) :
    let M (n : ℕ) := ((2*n-1:ℕ):ℝ)
    let compression (n : ℕ) := (n:ℝ)/M n
    let time (n : ℕ) := Real.toNNReal (M n^(ω₁-1)/compression n)
    let cutoff (n : ℕ) := Real.toNNReal (M n^ωℓ/((n:ℝ)*(density:ℝ)))
    let r (n : ℕ) := M n^(ω₁+α-1)/compression n
    (∀ B > (1:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let t₃ := N^(ω₃-1)
      let ε := N^(ξ-1)
      let R := N^(A+B+3)
      let f := deformedShiftGrowingRawHeatProfileTest (time n) density (cutoff n) (r n) R
      let χ := scaledShiftCutoff R
      ∀ (u : UpperEntries n) (r₀ η₀ : ℝ), 0 < r₀ → r₀ ≤ 1 →
        N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 10 B →
        N^δ*η₀ ≤ t₃ → t₃ ≤ N^(-δ)*r₀^2 →
        (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        ∀ x : ℝ, |x| ≤ N^σ → ‖deformedShiftCharacteristicAreaResidual u t₃ f χ ε x‖ ≤ C*N^(-c)) →
    ∃ cV > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let g₀ := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      ∀ (u : UpperEntries n) (G g s : ℝ), 0 < G → G ≤ 1 → N^(d-1) ≤ g →
        N^d*g ≤ s → s ≤ N^(-d)*G^2 → τ*N^(ω₀-1) ≤ s →
        RegularAt u 0 G g 10 A → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
        ∀ a x : ℝ, |x| ≤ N^σ →
          ‖charFun ((gaussianFrom u s).map (fun w => shiftSpectralStatistic g₀ w-a)) x‖ ≤
            N^(-(cV/2)*x^2)+|x| *(C*N^(-c)/(2*Real.pi))+3*N^(-D) := by

  intro M compression time cutoff r hResidual
  refine exists_eventually_lsy_deformedRaw_damping_of_areaResidual_at_seed_height
    hδ hδd hδ₄ hτ hGap₀ hLowPower hA hD hω₁ hα hJump hGap hω₃ hHeight hρ ?_
  intro B hB
  obtain ⟨C,hC,c,hc,hRes⟩ := hResidual B hB
  refine ⟨C,hC,c,hc,hRes.mono fun n hn => ?_⟩
  intro N t₃ ε R f χ η₀ u r₀ hr hr₁ hLow hWall hReg hLo hHi hDiag x hx
  exact hn u r₀ η₀ hr hr₁ hLow hWall hReg hLo hHi hDiag x hx

end LevyProbe
