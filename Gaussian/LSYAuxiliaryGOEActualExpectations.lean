module

public import Gaussian.LSYAuxiliaryGOERealExpectation

/-! A single stationary auxiliary row controls both actual expectations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- The same stationary row gives the full real factorial comparison and the
translated Fourier-band comparison. The Fourier constant is chosen before
the rank power and is uniform in the added shift. -/
theorem exists_eventually_lsy_auxiliaryGOE_actual_expectations
    {k : ℕ} {F : (Fin (k+1) → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFC : HasCompactSupport F)
    {L : ℝ≥0} (hLip : LipschitzWith L F)
    {A B S : ℝ} (hB : ∀ u, ‖F u‖ ≤ B) (hSupport : ∀ u i, S < |u i| → F u = 0)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ) (hA : 0 ≤ A) :
    ∃ Bχ ≥ 0, ∀ {q r D : ℝ}, 0 < q → q < 1/2 → r ≤ D →
      ∀ᶠ n : ℕ in atTop,
        let N := ((n+1:ℕ):ℝ)
        let J := goeCentralLabelTuples (n+1) k ⌊N^q⌋₊
        let γ := (k+1:ℕ)*q
        let G := goeFourierBandTupleTest (fun v => (F v:ℂ)) χ
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {Z : Ω → Fin (n+1) → ℝ} {g : Ω → (Fin (n+1) → ℝ) × ℝ} {ζ : Ω → ℝ} {t : ℝ},
        0 ≤ t → HasLaw Z (((goe (n+1)).map ascendingGOEEigenvalue).map
          (fun d => dysonOUScale t • d)) P →
        AEMeasurable g P → AEMeasurable ζ P →
        ∀ {good : Set Ω}, MeasurableSet good → P.real goodᶜ ≤ N^(-D) →
        (∀ᵐ w ∂P.restrict good, ∀ j ∈ J, ∀ i,
          |N*semicircleDensity 0*(Z w (j i)/dysonOUScale t)-
            ((g w).1 (j i)+(ζ w-(g w).2))| ≤ A*N^(-r)) →
        ‖factorialTest (goe (n+1)) 0 (semicircleDensity 0) F-
          (∫ w, ∑ j ∈ J, F (fun i => (g w).1 (j i)+(0+ζ w-(g w).2)) ∂P)‖ ≤
          (3:ℝ)^(k+1)*(L:ℝ)*A*N^(γ-r)+4*B*N^((k+1:ℕ)-D) ∧
        ∀ s : ℝ, ‖(∫ w, ∑ j ∈ J, G (fun i => (g w).1 (j i)+(s+ζ w-(g w).2)) ∂P)-
          goeUnfoldedFactorialExpectation J G s‖ ≤ Bχ*N^(γ-r) := by
  let Q (u : Fin (k+1) → ℝ) : ℂ := F u
  have hQ : ContDiff ℝ ∞ Q := Complex.ofRealCLM.contDiff.comp hF
  have hQC : HasCompactSupport Q := hFC.of_isClosed_subset isClosed_closure
    (closure_mono fun u hu hf => by
      change Q u ≠ 0 at hu
      change F u = 0 at hf
      exact hu (by simp [Q,hf]))
  obtain ⟨Lχ,B₀,hLχ,hB₀,hBand⟩ := norm_goeFourierBandExpectation_sub_coupled_le hQ hQC hχ hχC
  let Bχ := (3:ℝ)^(k+1)*(Lχ*A+2*B₀)
  refine ⟨Bχ,by dsimp only [Bχ]; positivity,?_⟩
  intro q r D hq hq' hrD
  have hReal := (tendsto_add_atTop_nat 1).eventually
    (eventually_norm_factorialTest_goe_sub_native_band_power (r:=r) (D:=D)
      hq hq' hA hLip hB hSupport)
  filter_upwards [hReal] with n hReal
  intro N J γ G Ω _ P _ Z g ζ t ht hZ hg hζ good hGood hTail hRow
  let Y (w : Ω) := (g w).1
  let shift (w : Ω) := ζ w-(g w).2
  have hY : AEMeasurable Y P := measurable_fst.comp_aemeasurable hg
  have hShift : AEMeasurable shift P := hζ.sub (measurable_snd.comp_aemeasurable hg)
  refine ⟨?_,?_⟩
  · have h := hReal ht hZ hY hShift hGood hTail hRow
    simpa only [zero_add,Y,shift] using h
  · intro s
    have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.succ_pos n)
    have hC : 0 ≤ A*N^(-r) := by positivity
    have hBound := hBand ht hZ hY hShift J hC hGood hRow s
    have hArguments (w : Ω) (j : Fin (k+1) ↪ Fin (n+1)) :
        (fun i => Y w (j i)+shift w+s) =
        (fun i => (g w).1 (j i)+(s+ζ w-(g w).2)) := by
      funext i
      dsimp only [Y,shift]
      ring
    rw [norm_sub_rev] at hBound
    simp only [hArguments] at hBound
    have hCard : (J.card:ℝ) ≤ 3^(k+1)*N^γ := cast_card_goeCentralLabelTuples_le (Nat.succ_pos n) hq.le
    have hTail' : P.real goodᶜ ≤ N^(-r) :=
      hTail.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hrD))
    have hTerm : Lχ*(A*N^(-r))+2*B₀*P.real goodᶜ ≤ (Lχ*A+2*B₀)*N^(-r) := by
      calc
        _ ≤ Lχ*(A*N^(-r))+2*B₀*N^(-r) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail' (by positivity))
        _ = _ := by ring
    refine hBound.trans ((mul_le_mul hCard hTerm (by positivity) (by positivity)).trans_eq ?_)
    calc
      _ = Bχ*(N^γ*N^(-r)) := by dsimp only [Bχ]; ring
      _ = _ := by rw [← Real.rpow_add hN,← sub_eq_add_neg]

end LevyProbe
