module

public import Gaussian.DysonPaddedNativeEndpointWindow
public import Gaussian.DysonEndpointRealTraceMesh
public import Gaussian.DysonEndpointRealTraceLaw
public import Gaussian.NativeFreeSpectralMeasureBridge
public import Gaussian.LSYNativeEndpointTraceScale
public import Gaussian.SchurFluctuationAveragingNativeHighMoments

/-! Native endpoint traces on the same padded comparison carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

private theorem dysonPadded_nativeEndpoint_stepRoom {N T : ℝ} (hN₂ : 2 ≤ N) (hTHalf : T ≤ 1/2) :
    T+(N^16)⁻¹ ≤ 1 := by
  have hNpow : (2:ℝ) ≤ N^16 := (by norm_num : (2:ℝ) ≤ 2^16).trans
    (pow_le_pow_left₀ (by norm_num) hN₂ 16)
  have hHalf : (N^16)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hNpow
  linarith only [hTHalf,hHalf]

/-- The native GOE endpoint of any chosen padded comparison satisfies its
uniform real trace estimate on the original Brownian carrier. -/
theorem eventually_measureReal_dysonPadded_nativeGOE_centerTrace {ε D : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type*} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
      {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
      {center : Bool → Fin (n+1)} {outer gap : ℝ} {initial : Bool → A → Fin (n+1) → ℝ}
      (R : DysonPaddedPairWindow P Q 1 center outer gap initial) (b : Bool) (T : ℝ),
      0 ≤ T → T ≤ 1/2 →
      (∀ t : Icc (0:ℝ) 1, HasLaw (fun w => R.nativePath b w t)
        (((goe (n+1)).map ascendingGOEEigenvalue).map (fun d => dysonOUScale t.val • d)) (P.prod Q)) →
      let N := ((n+1:ℕ):ℝ)
      let x (w : A × DysonPaddedBrownianSamples n) := extendDysonWindowPath zero_le_one (R.nativePath b w)
      (P.prod Q).real {w | ∃ s ∈ Icc (0:ℝ) T, ∃ η ≥ N⁻¹,
        3*N^ε/(N*η) < |(stieltjesVector (x w s) ⟨0,η⟩).re|} ≤ N^(-D) := by
  let D₀ := D+20
  let hSucc := tendsto_add_atTop_nat 1
  filter_upwards [hSucc.eventually (eventually_measureReal_dyson_endpointRealTrace_of_stepRoom (D:=D) hε.le),
    hSucc.eventually (eventually_exists_goe_empiricalSpectralMeasure_CDF_discrepancy_le hε D₀),
    eventually_ge_atTop (3:ℕ)] with n hMesh hGOE hn
  intro A _ P _ Q _ center outer gap initial R b T hT hTHalf hLaw N x
  let hOne : (0:ℝ) ≤ 1 := zero_le_one
  let hQ := P.prod Q
  let Ω := A × DysonPaddedBrownianSamples n
  let σ := Real.sqrt (2/N)
  let W (i : Fin (n+1)) (s : ℝ≥0) (w : Ω) := R.nativeBrownian (dysonPaddedRank (center b) i) s w.2
  have hW : (∀ i, IsBrownianReal (W i) hQ) ∧
      ∀ᵐ w ∂hQ, DysonPathOn 1 (fun t i => σ*W i t.toNNReal w) (x w) := R.nativePath_brownian_graph b
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hN : 0 < N := (by norm_num : (0:ℝ)<2).trans_le hN₂
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ₁ : σ ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow]
    exact (div_le_one hN).2 hN₂⟩)
  have hRoom : T+(N^16)⁻¹ ≤ 1 := dysonPadded_nativeEndpoint_stepRoom hN₂ hTHalf
  have hT₁ : T ≤ 1 := hTHalf.trans (by norm_num)
  obtain ⟨good,hGood,hCountTail,hCount⟩ := hGOE
  let I₀ := Ici N⁻¹
  let J₀ : Set ℝ := {0}
  have hη₀ (η : ℝ) (hη : η ∈ I₀) : 0 < η := (inv_pos.mpr hN).trans_le hη
  have hZ (η : ℝ) : (((0:ℝ):ℂ)+(η:ℂ)*Complex.I) = ⟨0,η⟩ := by
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re]
  have hNode₀ (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      hQ.real {w | ∃ E ∈ J₀, ∃ η ∈ I₀, let z := (E:ℂ)+(η:ℂ)*Complex.I
        2*N^ε/(N*η) < |(stieltjesVector (x w s) z).re-(0:ℝ)|} ≤ N^(-D₀) := by
    have hL := hLaw ⟨s,hs.1,hs.2.trans hT₁⟩
    have hEq : (fun w => x w s) = fun w => R.nativePath b w ⟨s,hs.1,hs.2.trans hT₁⟩ :=
      funext fun w => extendDysonWindowPath_of_mem hOne _ ⟨hs.1,hs.2.trans hT₁⟩
    have hL' := hL.congr (.of_forall fun w => congrFun hEq w)
    have hTail := measureReal_scaledGOE_centerRealTrace_le_of_endpointLaw (by omega : 0 < n+1)
      (dysonOUScale_pos hs.1) hL' I₀ hη₀ hCountTail hCount
    refine (measureReal_mono ?_).trans hTail
    rintro w ⟨E,hE,η,hη,hBad⟩
    have hE₀ : E = 0 := hE
    subst E
    refine ⟨η,hη,?_⟩
    have he : 2*N^(ε-1)/η = 2*N^ε/(N*η) := by rw [Real.rpow_sub hN,Real.rpow_one]; ring
    rw [he]
    simpa only [hZ,sub_zero] using hBad
  have hTrace₀ := hMesh hW.1 x (fun _ _ _ => 0) J₀ I₀ (K:=2) hT hT₁ hRoom hσ hσ₁
    hW.2 (fun η hη => hη) (fun s hs t ht E hE η hη => by
      rw [sub_self,abs_zero]
      exact div_nonneg (sub_nonneg.mpr ht.1) (pow_nonneg (hη₀ η hη).le 3)) hNode₀
  refine (measureReal_mono ?_).trans hTrace₀
  rintro w ⟨s,hs,η,hη,hBad⟩
  exact ⟨s,hs,0,mem_singleton _,η,hη,by simpa only [hZ,sub_zero,show (2:ℝ)+1=3 by norm_num] using hBad⟩

/-- The two original native paths of a fixed padded window satisfy their own
all-time real-trace estimates on that same carrier. The native deterministic
comparison stays at the original native size and additive Gaussian time. -/
theorem exists_eventually_measureReal_dysonPadded_nativeEndpoint_trace
    {δ β A ε D : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hβ' : 4*β ≤ δ) (hβ₄ : β < 1/4)
    (hA : 1 < A) (hε : 0 < ε) (hD : 0 ≤ D) :
    let heightMax := 1/(16*A^2)
    ∃ K > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g : ℝ) (t₀ : ℝ≥0),
      let N := ((n+1:ℕ):ℝ)
      let P := (gaussianFrom u (t₀:ℝ)).prod (goe (n+1))
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
        {center : Bool → Fin (n+1)} {outer gap : ℝ}
        (R : DysonPaddedPairWindow P Q 1 center outer gap dysonPaddedMatrixStarts) (T : ℝ),
      0 ≤ T → T ≤ 1/2 → T ≤ (t₀:ℝ) →
      0 < G → G ≤ 1 → N^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      N^δ*g ≤ (t₀:ℝ) → (t₀:ℝ) ≤ N^(-δ)*G^2 → (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      let x (b : Bool) (w : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n) :=
        extendDysonWindowPath (zero_le_one : (0:ℝ) ≤ 1) (R.nativePath b w)
      (P.prod Q).real {w | ∃ s ∈ Icc (0:ℝ) T, ∃ E ∈ Icc (-(G/2)) (G/2),
          ∃ η ∈ Icc (N^(4*β-1)) heightMax,
            let z := (E:ℂ)+(η:ℂ)*Complex.I
            K*N^ε/(N*η) < |(stieltjesVector (x true w s) z).re-(freeStieltjes u ((t₀:ℝ)+s) E η).re|} ≤ N^(-D) ∧
      (P.prod Q).real {w | ∃ s ∈ Icc (0:ℝ) T, ∃ η ≥ N⁻¹,
        3*N^ε/(N*η) < |(stieltjesVector (x false w s) ⟨0,η⟩).re|} ≤ N^(-D) := by
  intro heightMax
  let D₀ := D+20
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; linarith only [hD]
  have hHeightMax : 0 < heightMax := by dsimp only [heightMax]; positivity
  obtain ⟨K,hK,hFixed⟩ := eventually_gaussianFrom_traceResponse_arbitraryPowerTail hβ hβ₄ hA hε hD₀
  refine ⟨K+1,by positivity,?_⟩
  let hSucc := tendsto_add_atTop_nat 1
  filter_upwards [hSucc.eventually hFixed,
    hSucc.eventually (eventually_lsy_nativeEndpoint_trace_scale hδ hβ hβ' hHeightMax),
    hSucc.eventually (eventually_measureReal_dyson_endpointRealTrace_of_stepRoom (D:=D) hε.le),
    eventually_measureReal_dysonPadded_nativeGOE_centerTrace (D:=D) hε,
    eventually_ge_atTop (3:ℕ)] with n hFixed hScale hMesh hGOE hn
  intro u G g t₀ N P Q _ center outer gap R T hT hTHalf hT₀ hG hG₁ hg hReg ht₀ ht₁ hDiag x
  let hOne : (0:ℝ) ≤ 1 := zero_le_one
  let hQ := P.prod Q
  let ASeed := UpperEntries (n+1) × UpperEntries (n+1)
  let Ω := ASeed × DysonPaddedBrownianSamples n
  let σ := Real.sqrt (2/N)
  let W (b : Bool) (i : Fin (n+1)) (s : ℝ≥0) (w : Ω) :=
    R.nativeBrownian (dysonPaddedRank (center b) i) s w.2
  have hW (b : Bool) : (∀ i, IsBrownianReal (W b i) hQ) ∧
      ∀ᵐ w ∂hQ, DysonPathOn 1 (fun t i => σ*W b i t.toNNReal w) (x b w) :=
    R.nativePath_brownian_graph b
  have hN₂ : 2 ≤ N := by dsimp only [N]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hN : 0 < N := (by norm_num : (0:ℝ)<2).trans_le hN₂
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ)≤2).trans hN₂
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ₁ : σ ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow]
    exact (div_le_one hN).2 hN₂⟩)
  have hRoom : T+(N^16)⁻¹ ≤ 1 := dysonPadded_nativeEndpoint_stepRoom hN₂ hTHalf
  have hT₁ : T ≤ 1 := hTHalf.trans (by norm_num)
  have hLaw (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :=
    DysonPaddedPairWindow.hasLaw_native_matrixEndpoints u t₀ R ⟨t,ht.1,ht.2.trans hT₁⟩
  let J₁ := Icc (-(G/2)) (G/2)
  let I₁ := Icc (N^(4*β-1)) heightMax
  let m (s E η : ℝ) := (freeStieltjes u ((t₀:ℝ)+s) E η).re
  have hI₁ (η : ℝ) (hη : η ∈ I₁) : N⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hβ])).trans hη.1
  have hη₁ (η : ℝ) (hη : η ∈ I₁) : 0 < η := (inv_pos.mpr hN).trans_le (hI₁ η hη)
  obtain ⟨ht₀pos,hg',hNativeScale,_,hTime⟩ := hScale G g (t₀:ℝ) T hG hG₁ hg ht₀ ht₁ hT₀
  have hNode₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      hQ.real {w | ∃ E ∈ J₁, ∃ η ∈ I₁, let z := (E:ℂ)+(η:ℂ)*Complex.I
        K*N^ε/(N*η) < |(stieltjesVector (x true w s) z).re-m s E η|} ≤ N^(-D₀) := by
    have hL := (hLaw s hs).1
    have hEq : (fun w => x true w s) = fun w => R.nativePath true w ⟨s,hs.1,hs.2.trans hT₁⟩ :=
      funext fun w => extendDysonWindowPath_of_mem hOne _ ⟨hs.1,hs.2.trans hT₁⟩
    rw [← hEq] at hL
    apply measureReal_realTraceDeviation_le_of_gaussianEndpointLaw hL J₁ I₁ hη₁
      (fun η => K*N^ε/(N*η)) (m:=fun E η => freeStieltjes u ((t₀:ℝ)+s) E η)
    have hUp : (t₀:ℝ)+s ≤ N^(-β)*G := ((hTime s hs).2).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hG₁)]) (by positivity))
    simpa only [J₁,I₁,zero_sub,zero_add] using hFixed u 0 G g ((t₀:ℝ)+s) hG hG₁ hg' hNativeScale
      (regularAt_height_one_of_ten hReg) (hTime s hs).1 hUp hDiag
  have hTrace₁ := hMesh (hW true).1 (x true) m J₁ I₁ hT hT₁ hRoom hσ hσ₁ (hW true).2 hI₁
    (fun s hs t ht E _ η hη => by
      have hM := norm_freeStieltjes_time_sub_le_inverseHeightCube (by omega : 0 < n+1) u
        (add_nonneg ht₀pos.le hs.1) (add_le_add_right ht.1 _) (E:=E) (hη₁ η hη)
      have hRe := (Complex.abs_re_le_norm _).trans hM
      rw [Complex.sub_re,add_sub_add_left_eq_sub] at hRe
      exact hRe) hNode₁
  refine ⟨hTrace₁,?_⟩
  exact hGOE R false T hT hTHalf (fun t =>
    (DysonPaddedPairWindow.hasLaw_native_matrixEndpoints u t₀ R t).2)

end LevyProbe
