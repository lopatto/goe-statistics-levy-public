module

public import Gaussian.LSYNativeEndpointSupportProbability
public import Gaussian.LSYGOEEndpointSupportProbability
public import Gaussian.LSYPaddedPublishedFactorial
public import Gaussian.DysonPaddedPublishedProbability

/-! Both endpoint factorial tests pass through the same original padding carrier.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- Apply the physical and support failures on one observation to both
padded factorial tests, with the matched microscopic density. -/
theorem DysonPaddedPairWindow.norm_both_lsy_endpoint_tests_sub_le
    {n : ℕ} {u : UpperEntries (n+1)} {s : ℝ} {Q : Measure (DysonPaddedBrownianSamples n)}
    [IsProbabilityMeasure Q] {center : Bool → Fin (n+1)} {outer gap : ℝ}
    (R : DysonPaddedPairWindow ((gaussianFrom u s).prod (goe (n+1))) Q 1 center outer gap
      dysonPaddedMatrixStarts)
    (E : ℝ) (t : Icc (0:ℝ) ((1:ℝ≥0):ℝ))
    {k : ℕ} {F : (Fin k → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S B q D : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (hSupport : ∀ v i, S < |v i| → F v = 0)
    (loX hiX loY hiY : Fin (n+1)) :
    let N := ((n+1:ℕ):ℝ)
    let rho := semicircleDensity 0
    let P := ((gaussianFrom u s).prod (goe (n+1))).prod Q
    HasLaw (fun p => R.nativePath true p t)
        ((gaussianFrom u (s+t.val)).map ascendingGOEEigenvalue) P →
    HasLaw (fun p => R.nativePath false p t)
        ((gaussianMixture (goe (n+1)) t.val).map ascendingGOEEigenvalue) P →
    2*rho*N^(-99:ℝ) ≤ 1 →
    ((Finset.Icc loX hiX).card:ℝ) ≤ 3*N^q → ((Finset.Icc loY hiY).card:ℝ) ≤ 3*N^q →
    P.real {p | ¬(N*rho*(R.nativePath true p t loX-E) < -S-1 ∧
        S+1 < N*rho*(R.nativePath true p t hiX-E))} ≤ N^(-D) →
    P.real {p | ¬(N*rho*R.nativePath false p t loY < -S-1 ∧
        S+1 < N*rho*R.nativePath false p t hiY)} ≤ N^(-D) →
    (∀ b : Bool, P.real {p | ∃ i, N^(-100:ℝ) <
        |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i|} ≤ N^(-D)) →
    let error := 3^k*(L:ℝ)*(2*rho)*N^(q*(k:ℝ)-99)+(1+(2:ℝ)^k)*B*2*N^((k:ℝ)-D)
    let normalized (b : Bool) := DysonPaddedPairWindow.normalizedEndpointMatrixLaw
      ((gaussianFrom u s).prod (goe (n+1))) Q center outer gap dysonPaddedMatrixStarts 0 b t
    ‖factorialTest (gaussianFrom u (s+t.val)) E rho F-
      factorialTest (normalized true) (dysonPaddedEnergyScale n*E) rho F‖ ≤ error ∧
    ‖factorialTest (gaussianMixture (goe (n+1)) t.val) 0 rho F-
      factorialTest (normalized false) 0 rho F‖ ≤ error := by
  intro N rho P hX hY hTiny hCardX hCardY hFailX hFailY hPad error normalized
  have hrho : 0 < rho := by unfold rho; rw [semicircleDensity_zero]; positivity
  have hErr : 0 ≤ N^(-100:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hEX : |E-E| ≤ N^(-100:ℝ) := by rw [sub_self,abs_zero]; exact hErr
  have hEY : |(0:ℝ)-0| ≤ N^(-100:ℝ) := by rw [sub_self,abs_zero]; exact hErr
  constructor
  · simpa only [normalized,error,add_zero] using
      R.norm_factorialTest_sub_le_published_padding_power 0 E E rho hrho true t
        (gaussianFrom u (s+t.val)) hX hLip le_rfl hB hSupport loX hiX hTiny hEX hCardX
        (hPad true) hFailX
  · simpa only [normalized,error,mul_zero,add_zero] using
      R.norm_factorialTest_sub_le_published_padding_power 0 0 0 rho hrho false t
        (gaussianMixture (goe (n+1)) t.val) hY hLip le_rfl hB hSupport loY hiY hTiny hEY hCardY
        (hPad false) (by simpa only [sub_zero] using hFailY)

/-- The paired endpoint test estimate at a fixed size and arbitrary
admissible native start. -/
def lsyPaddedBothEndpointTestBoundAt (n k : ℕ) (δ A ω₁ q D B : ℝ)
    (L : ℝ≥0) (F : (Fin k → ℝ) → ℝ) : Prop :=
  let rho := semicircleDensity 0
  let C := max (A+3) 5
  ∀ (u : UpperEntries (n+1)) (G g s : ℝ), s ≤ 1 →
    0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
    (∀ i j, i ≠ j → symmetricFill u i j = 0) →
    let N := ((n+1:ℕ):ℝ)
    let P := (gaussianFrom u s).prod (goe (n+1))
    ‖u‖ ≤ N^A →
    ∀ (ix iy : Fin (n+1)), let center : Bool → Fin (n+1) := fun b => if b then ix else iy
    ∀ (t : Icc (0:ℝ) ((1:ℝ≥0):ℝ)),
    t.val ≤ 2*N^(ω₁-1) →
    N^δ*g ≤ s+t.val → s+t.val ≤ N^(-δ)*G^2 →
    let E := freeClassicalLocation u (s+t.val) ix
    |E| ≤ G/8 →
    ∀ (Q : Measure (DysonPaddedBrownianSamples n)), IsProbabilityMeasure Q →
    ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(C+200)) (N^5) dysonPaddedMatrixStarts,
    HasLaw (fun p => R.nativePath true p t)
      ((gaussianFrom u (s+t.val)).map ascendingGOEEigenvalue) (P.prod Q) →
    HasLaw (fun p => R.nativePath false p t)
      (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t.val • d)) (P.prod Q) →
    let error := 3^k*(L:ℝ)*(2*rho)*N^(q*(k:ℝ)-99)+(1+(2:ℝ)^k)*B*2*N^((k:ℝ)-D)
    let normalized (b : Bool) := DysonPaddedPairWindow.normalizedEndpointMatrixLaw P Q center
      (2*N^(C+200)) (N^5) dysonPaddedMatrixStarts 0 b t
    let e := dysonPaddedEnergyScale n*E
    ‖factorialTest (gaussianFrom u (s+t.val)) E rho F-factorialTest (normalized true) e rho F‖ ≤ error ∧
    ‖factorialTest (gaussianMixture (goe (n+1)) t.val) 0 rho F-factorialTest (normalized false) 0 rho F‖ ≤ error

/-- The original Appendix C carrier transfers the actual deformed and
additive GOE factorial observables to the corresponding normalized
matrix endpoints, with the same explicit vanishing power bound on both.
The input test is at the matched semicircle microscopic density. -/
theorem eventually_lsy_padded_both_endpoint_tests
    {δ A ω₀ ω₁ q ξ D : ℝ} (hδ : 0 < δ) (hA : 1 < A)
    (hω₀ : ω₀ ≤ 1) (hω₁ : ω₁ < ω₀/3) (hξ : 0 < ξ) (hξq : ξ < q)
    (hqδ : q ≤ δ) (hq₀ : q ≤ ω₀/2) (hD : 0 ≤ D)
    {k : ℕ} {F : (Fin k → ℝ) → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {S B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (hSupport : ∀ v i, S < |v i| → F v = 0) :
    ∀ᶠ n : ℕ in atTop, lsyPaddedBothEndpointTestBoundAt n k δ A ω₁ q D B L F := by
  let rho := semicircleDensity 0
  have hrho : 0 < rho := by unfold rho; rw [semicircleDensity_zero]; positivity
  have hA₀ := zero_lt_one.trans hA
  have hρlo : (1/A)/Real.pi ≤ rho := by
    unfold rho
    rw [semicircleDensity_zero]
    exact div_le_div_of_nonneg_right ((div_le_one hA₀).2 hA.le) Real.pi_pos.le
  have hρhi : rho ≤ A/Real.pi := by
    unfold rho
    rw [semicircleDensity_zero]
    exact div_le_div_of_nonneg_right hA.le Real.pi_pos.le
  have hNlim : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hSmall := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (99:ℝ))).comp hNlim).eventually_le_const
    (show 0 < 1/(2*rho) by positivity)
  have hNative := eventually_lsy_native_endpoint_support_failure_le.{0}
    (Q:=0) (S:=S) hδ hA hξ hξq hqδ le_rfl hD
  have hGOE := eventually_lsy_goe_endpoint_support_failure_le.{0}
    (S:=S) hξ hξq hq₀ hω₀ hω₁ (K:=2) (by norm_num) D
  have hPadding := eventually_measureReal_dysonPaddedPairWindow_original_bad_le A D
  refine (((hSmall.and hNative).and hGOE).and hPadding).mono ?_
  intro n hn
  unfold lsyPaddedBothEndpointTestBoundAt
  intro rho C u G g s hs hG hG₁ hg hReg hDiag N P hu ix iy center t hClock htL htU E hE Q hQ R hX hY error normalized e
  obtain ⟨⟨⟨hSmall,hNative⟩,hGOE⟩,hPadding⟩ := hn
  letI : IsProbabilityMeasure Q := hQ
  have hXρ : |freeClassicalLocation u (s+t.val) ix-E| ≤ 0/N := by unfold E; rw [sub_self,abs_zero,zero_div]
  obtain ⟨loX,hiX,hCardX,hFailX⟩ :=
    hNative u G g (s+t.val) hG hG₁ hg hReg htL htU hDiag ix hE E rho hρlo hρhi hXρ
  obtain ⟨loY,hiY,hCardY,hFailY⟩ := hGOE t.val t.property.1 hClock
  have hYLaw : HasLaw (fun p => R.nativePath false p t)
      ((gaussianMixture (goe (n+1)) t.val).map ascendingGOEEigenvalue) (P.prod Q) := by
    rw [gaussianMixture_goe_ascending_eq_scaled (n+1) t.property.1]
    exact hY
  have hTiny : 2*rho*N^(-99:ℝ) ≤ 1 := by
    have h : N^(-99:ℝ) ≤ 1/(2*rho) := hSmall
    calc
      _ ≤ (2*rho)*(1/(2*rho)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := mul_one_div_cancel (show 2*rho ≠ 0 from (mul_pos (by norm_num) hrho).ne')
  have hPadBoth := hPadding u s hs center R hu
  have hPadAt (b : Bool) :
      (P.prod Q).real {p | ∃ i, N^(-100:ℝ) <
        |R.paddedEndpoint b p t (dysonPaddedRank (center b) i)-R.nativePath b p t i|} ≤ N^(-D) := by
    refine (measureReal_mono ?_).trans hPadBoth
    rintro p ⟨i,hi⟩
    exact ⟨b,t,i,hi⟩
  exact R.norm_both_lsy_endpoint_tests_sub_le E t hLip (S:=S) (B:=B) (q:=q) (D:=D)
    hB hSupport loX hiX loY hiY hX hYLaw hTiny hCardX hCardY
    (hFailX (P:=P.prod Q) (x:=fun p => R.nativePath true p t) hX)
    (hFailY (P:=P.prod Q) (x:=fun p => R.nativePath false p t) hYLaw) hPadAt

end LevyProbe
