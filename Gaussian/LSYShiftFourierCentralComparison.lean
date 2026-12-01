module

public import Gaussian.LSYFactorialShiftFourierComparison

/-! One common central amplitude compares the two actual factorial expectations. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

set_option maxHeartbeats 600000 in
/-- LSY (7.16)--(7.38) in the original unfolded coordinates. This binds
the two real factorial errors, independence on their respective carriers,
the common reference law, and the auxiliary truncated band comparison.
The growing-frequency tails are controlled here from the single test. -/
theorem exists_eventually_lsy_centralFactorialComparison
    {k : ℕ} {δ ρ η εfreq : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hρ : 0 < ρ)
    (hRate : ρ+η ≤ 1/4) (hFreq : 0 < εfreq)
    {F : (Fin (k+1) → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFC : HasCompactSupport F)
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ContDiff ℝ ∞ (fun ξ => (χ ξ:ℂ)))
    (hχC : HasCompactSupport (fun ξ => (χ ξ:ℂ))) (hRange : ∀ ξ, χ ξ ∈ Icc (0:ℝ) 1)
    {σ : ℝ} (hCut : ∀ ξ, |ξ| ≤ σ → χ ξ = 1)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκCut : ∀ ξ, χ ξ = 0 ∨ κ ξ = 1)
    {S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hBand : tsupport κ ⊆ Icc (-S) S) (hEta : 2*Real.pi^2*V*S^2 < η)
    {Cx Cz KPx KPz B D : ℝ}
    (hCx : 0 ≤ Cx) (hCz : 0 ≤ Cz) (hPx : 0 ≤ KPx) (hPz : 0 ≤ KPz) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let γ := (k+1:ℕ)*δ
      let R := N^(δ/2)
      let A := N^εfreq
      let J := goeCentralLabelTuples n k ⌊N^δ⌋₊
      let G := goeFourierBandTupleTest (fun v => (F v:ℂ)) (fun ξ => (χ ξ:ℂ))
      ∀ {Ωₓ Ωz : Type} [MeasurableSpace Ωₓ] [MeasurableSpace Ωz]
        (Pₓ : Measure Ωₓ) (Pz : Measure Ωz) [IsProbabilityMeasure Pₓ] [IsProbabilityMeasure Pz]
        (μ : Measure ((Fin n → ℝ) × ℝ)) [IsProbabilityMeasure μ]
        (gₓ : Ωₓ → (Fin n → ℝ) × ℝ) (gz : Ωz → (Fin n → ℝ) × ℝ)
        (ζₓ : Ωₓ → ℝ) (ζz : Ωz → ℝ),
      HasLaw gₓ μ Pₓ → HasLaw gz μ Pz →
      AEMeasurable ζₓ Pₓ → AEMeasurable ζz Pz →
      IndepFun ζₓ gₓ Pₓ → IndepFun ζz gz Pz →
      ∀ (v : ℝ≥0) (b sₓ sz : ℝ), (v:ℝ) ≤ V*Real.log N → |b| ≤ R →
      (∀ ξ, σ < |ξ| → |ξ| ≤ A → ‖charFun (Pₓ.map ζₓ) (2*Real.pi*ξ)‖ ≤ Cx*N^(-(ρ+γ))) →
      (∀ ξ, σ < |ξ| → |ξ| ≤ A → ‖charFun (Pz.map ζz) (2*Real.pi*ξ)‖ ≤ Cz*N^(-(ρ+γ))) →
      (Pₓ.map ζₓ).real {y | R < |sₓ+y|} ≤ KPx*N^(-(ρ+γ)) →
      (Pz.map ζz).real {y | R < |sz+y|} ≤ KPz*N^(-(ρ+γ)) →
      (∀ t : ℝ, |t| ≤ 5*R →
        ‖(∫ w, ∑ j ∈ J, G (fun i => (gz w).1 (j i)+(t+ζz w-(gz w).2)) ∂Pz)-
          goeUnfoldedFactorialExpectation J G t‖ ≤ B*N^(-(ρ+η))) →
      (∀ ξ, ξ ∈ tsupport (fun ξ => (χ ξ:ℂ)) →
        ‖charFun (Pz.map ζz) (2*Real.pi*ξ)-charFun (gaussianReal b v) (2*Real.pi*ξ)‖ ≤
          D*N^(-(ρ+η+γ))) →
      ∀ (Lₓ Lz : Measure (UpperEntries n)) (Eₓ Ez ρₓ ρz eₓ ez : ℝ),
      ‖factorialTest Lₓ Eₓ ρₓ F-
        (∫ w, ∑ j ∈ J, F (fun i => (gₓ w).1 (j i)+(sₓ+ζₓ w-(gₓ w).2)) ∂Pₓ)‖ ≤ eₓ →
      ‖factorialTest Lz Ez ρz F-
        (∫ w, ∑ j ∈ J, F (fun i => (gz w).1 (j i)+(sz+ζz w-(gz w).2)) ∂Pz)‖ ≤ ez →
      ‖factorialTest Lₓ Eₓ ρₓ F-factorialTest Lz Ez ρz F‖ ≤ eₓ+C*N^(-ρ)+ez := by
  let Q (u : Fin (k+1) → ℝ) : ℂ := F u
  have hQ : ContDiff ℝ ∞ Q := Complex.ofRealCLM.contDiff.comp hF
  have hQC : HasCompactSupport Q := hFC.of_isClosed_subset isClosed_closure
    (closure_mono fun u hu hf => by
      change Q u ≠ 0 at hu
      change F u = 0 at hf
      exact hu (by simp [Q,hf]))
  obtain ⟨Cmass,hMass,T,hT,hCommon⟩ := exists_shiftFourier_commonAmplitude_of_indepFun hδ.le hQ hQC
  let γ : ℝ := (k+1:ℕ)*δ
  obtain ⟨m,hm⟩ := exists_nat_ge ((γ+ρ)/εfreq)
  have hPow : γ+ρ ≤ εfreq*(m:ℝ) := by
    have h := (div_le_iff₀ hFreq).mp hm
    simpa only [mul_comm] using h
  obtain ⟨C,hC,hCompare⟩ := exists_eventually_lsy_shiftFourier_twoExpectations
    hδ hδ' hρ hRate hQ hQC χ hχM hχ hχC hRange hCut hκ hκCut hS hV hBand hEta
    hMass (hT m) hCx hCz hPx hPz hB hD
  refine ⟨C,hC,?_⟩
  filter_upwards [hCompare,eventually_gt_atTop (0:ℕ)] with n hCompare hn
  intro N _γ R A J G Ωₓ Ωz _ _ Pₓ Pz _ _ μ _ gₓ gz ζₓ ζz hLawₓ hLawz hζₓ hζz hIndₓ hIndz
    v b sₓ sz hv hb hdampₓ hdampz hTailₓ hTailz hGOE hNormal Lₓ Lz Eₓ Ez ρₓ ρz eₓ ez heₓ hez
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  obtain ⟨q,hq,hNorm,hTail,hRep⟩ := hCommon hn μ
  have hA : 1 ≤ A := Real.one_le_rpow hN₁ hFreq.le
  have hFreqTail := hTail m A hA
  have hSpectral : (∫ ξ in (Icc (-A) A)ᶜ, ‖q ξ‖) ≤ T m*N^(-ρ) := by
    refine hFreqTail.trans ?_
    change T m*N^γ/(N^εfreq)^m ≤ _
    rw [← Real.rpow_natCast,← Real.rpow_mul hN.le,mul_div_assoc,← Real.rpow_sub hN]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hPow])) (hT m)
  let νₓ := Pₓ.map ζₓ
  let νz := Pz.map ζz
  let _ : IsProbabilityMeasure νₓ := (Measure.isProbabilityMeasure_map_iff hζₓ).2 inferInstance
  let _ : IsProbabilityMeasure νz := (Measure.isProbabilityMeasure_map_iff hζz).2 inferInstance
  let qBand (ξ : ℝ) := q ξ*(χ ξ:ℂ)
  have hχBound (ξ : ℝ) : ‖(χ ξ:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hRange ξ).1]
    exact (hRange ξ).2
  have hObs (t : ℝ) (ht : |t| ≤ 5*R) :
      ‖(∫ y, shiftFourierEval qBand (t+y) ∂νz)-goeUnfoldedFactorialExpectation J G t‖ ≤
        B*N^(-(ρ+η)) := by
    rw [← (hRep Pz gz hLawz ζz hζz hIndz t).2 _ hχ hχC hχBound]
    exact hGOE t ht
  have hChar : ∀ᵐ ξ ∂volume, qBand ξ = 0 ∨
      ‖charFun νz (2*Real.pi*ξ)-charFun (gaussianReal b v) (2*Real.pi*ξ)‖ ≤ D*N^(-(ρ+η+γ)) := by
    refine ae_of_all _ fun ξ => ?_
    by_cases hξ : ξ ∈ tsupport (fun ξ => (χ ξ:ℂ))
    · exact Or.inr (hNormal ξ hξ)
    · left
      change q ξ*(χ ξ:ℂ) = 0
      rw [image_eq_zero_of_notMem_tsupport hξ,mul_zero]
  have hMiddle := hCompare hq hNorm hSpectral νₓ νz v b sₓ sz hv hb
    hdampₓ hdampz hTailₓ hTailz hObs hChar
  exact norm_factorialTest_sub_le_of_shiftFourier_comparison Pₓ Pz Lₓ Lz Eₓ Ez ρₓ ρz F J
    (fun w i => (gₓ w).1 i+(sₓ+ζₓ w-(gₓ w).2)) (fun w i => (gz w).1 i+(sz+ζz w-(gz w).2))
    νₓ νz sₓ sz eₓ ez _ heₓ hez (hRep Pₓ gₓ hLawₓ ζₓ hζₓ hIndₓ sₓ).1
    (hRep Pz gz hLawz ζz hζz hIndz sz).1 hMiddle

end LevyProbe
