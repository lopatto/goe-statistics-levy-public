module

public import Gaussian.DysonPaddedMatrixStarts
public import Gaussian.DysonPaddedNativeSupport
public import Gaussian.DysonPaddedPublishedScale
public import Gaussian.DysonPaddedPairComparison
public import Gaussian.GaussianNativeStartTail

/-! The original Appendix C overwhelming event on the actual matrix--GOE carrier.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

private theorem eventually_gaussianNativeStart_tail_le_power (D : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      2*N^2*Real.exp (-(N^2/2)) ≤ N^(-D) := by
  have hCast : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hDecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D+2) (1/2) (by norm_num)).comp hCast
  have hDecay' : Tendsto (fun n : ℕ => 2*((((n+1:ℕ):ℝ))^(D+2)*
       Real.exp (-(1/2)*((n+1:ℕ):ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using hDecay.const_mul (2:ℝ)
  filter_upwards [hDecay'.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn
  intro N
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast (Nat.succ_pos n)
  have hExp : Real.exp (-(N^2/2)) ≤ Real.exp (-(1/2)*N) := by
    apply Real.exp_le_exp.2
    nlinarith only [mul_le_mul_of_nonneg_right hN₁ hN.le]
  rw [Real.rpow_neg hN.le,← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hN D)).2
  calc
    _ ≤ (2*N^2*Real.exp (-(1/2)*N))*N^D := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hExp (by positivity)) (Real.rpow_nonneg hN.le _)
    _ = 2*(N^(D+2)*Real.exp (-(1/2)*N)) := by
      rw [Real.rpow_add hN,show N^(2:ℝ) = N^(2:ℕ) by exact Real.rpow_two N]
      ring
    _ ≤ _ := hn

private theorem measureReal_matrixStarts_norm_excess_le {n : ℕ} (hn : 2 ≤ n)
    (x : UpperEntries n) {s u : ℝ} (hs : s ≤ 1) (hu : 0 ≤ u)
    {E : Type*} [MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q] (b : Bool) :
    (((gaussianFrom x s).prod (goe n)).prod Q).real
      {p | (n:ℝ)*(‖x‖+u) < ‖dysonPaddedMatrixStarts b p.1‖} ≤
      2*(n:ℝ)^2*Real.exp (-(u^2/2)) := by
  let L := gaussianFrom x s
  let G := goe n
  let A := (L.prod G).prod Q
  let Ω := (UpperEntries n × UpperEntries n) × E
  let f : MeasurePreserving (Prod.fst : Ω → UpperEntries n × UpperEntries n) A (L.prod G) :=
    measurePreserving_fst
  let bnd := (n:ℝ)*(‖x‖+u)
  let K : Set (UpperEntries n) := {z | bnd < ‖ascendingGOEEigenvalue z‖}
  have hK : MeasurableSet K :=
    measurableSet_lt measurable_const (continuous_ascendingGOEEigenvalues n).norm.measurable
  cases b
  · let h₂ := (measurePreserving_snd : MeasurePreserving Prod.snd (L.prod G) G).comp f
    change A.real (((Prod.snd : UpperEntries n × UpperEntries n → UpperEntries n) ∘
      (Prod.fst : Ω → UpperEntries n × UpperEntries n)) ⁻¹' K) ≤ _
    have hMass := congrArg (fun μ : Measure (UpperEntries n) => μ K) h₂.map_eq
    rw [Measure.map_apply h₂.measurable hK] at hMass
    rw [Measure.real,hMass,← Measure.real]
    have hInc : K ⊆ {z | (n:ℝ)*u < ‖ascendingGOEEigenvalue z‖} := fun z hz =>
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg x)) (Nat.cast_nonneg n)).trans_lt hz
    exact (measureReal_mono hInc).trans (measureReal_goe_ascending_norm_excess_le hn hu)
  · let h₁ := (measurePreserving_fst : MeasurePreserving Prod.fst (L.prod G) L).comp f
    change A.real (((Prod.fst : UpperEntries n × UpperEntries n → UpperEntries n) ∘
      (Prod.fst : Ω → UpperEntries n × UpperEntries n)) ⁻¹' K) ≤ _
    have hMass := congrArg (fun μ : Measure (UpperEntries n) => μ K) h₁.map_eq
    rw [Measure.map_apply h₁.measurable hK] at hMass
    rw [Measure.real,hMass,← Measure.real]
    exact measureReal_gaussianFrom_ascending_norm_excess_le hn x hs hu

set_option linter.unusedVariables false in
/-- For both arbitrary native centers, the LSY v4 `N^(-100)` uniform
rank-and-time estimate and actual ghost separation hold simultaneously
for both endpoints of the original comparison. -/
theorem eventually_measureReal_dysonPaddedPairWindow_original_native_or_ghost_bad_le (C₀ D : ℝ) :
    let C := max (C₀+3) 5
    ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries (n+1)) (s : ℝ) (hs : s ≤ 1)
      (center : Bool → Fin (n+1)),
      let N := ((n+1:ℕ):ℝ)
      let P := (gaussianFrom x s).prod (goe (n+1))
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(C+200)) (N^5) dysonPaddedMatrixStarts,
      ‖x‖ ≤ N^C₀ →
      (P.prod Q).real {p | ∃ b,
        (∃ t k, N^(-100:ℝ) < |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|) ∨
        ∃ t k, |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)| < N^(C+200)} ≤ N^(-D) := by
  intro C
  have hC₀ : C₀+3 ≤ C := le_max_left _ _
  have hC₅ : 5 ≤ C := le_max_right _ _
  have hC : 0 < C := (by norm_num : (0:ℝ)<5).trans_le hC₅
  filter_upwards [eventually_ge_atTop (3:ℕ),eventually_dysonPadded_published_scale hC,
    eventually_dysonPadded_noise_tail_le_power (D+2),eventually_gaussianNativeStart_tail_le_power (D+2),
    DysonPaddedPairWindow.eventually_measureReal_native_position_bad_le (D+2)] with n hn hScale hNoise hStart hPos
  intro x s hs center N P Q _ R hx
  let A := P.prod Q
  let rough := N^C
  let outer := 2*N^(C+200)
  let gap := N^5
  have hn₂ : 2 ≤ n+1 := by omega
  have hN₄ : 4 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 4 ≤ n+1)
  have hN₁ : 1 ≤ N := (by norm_num : (1:ℝ)≤4).trans hN₄
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have h1 : N*‖x‖ ≤ N^(C-2) := calc
    _ ≤ N*N^C₀ := mul_le_mul_of_nonneg_left hx hN.le
    _ = N^(1+C₀) := by rw [Real.rpow_add hN,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hC₀])
  have h2 : N^2 ≤ N^(C-2) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hC₅])
  have h3 : N^3 ≤ N^(C-2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by push_cast; linarith only [hC₅])
  have hRough : N*(‖x‖+N) ≤ rough-8*N^3 := by
    have hLarge : 10*N^(C-2) ≤ rough := calc
      _ ≤ N^2*N^(C-2) := mul_le_mul_of_nonneg_right
        (by nlinarith only [hN₄,sq_nonneg (N-4)]) (Real.rpow_nonneg hN.le _)
      _ = _ := by
        rw [← Real.rpow_two,← Real.rpow_add hN,show 2+(C-2) = C by ring]
    nlinarith only [h1,h2,h3,hLarge]
  have hp (b : Bool) : A.real {p | ∃ t, rough < ‖R.nativePath b p t‖} ≤
      N^(-(D+2))+N^(-(D+2)) := by
    refine (hPos R b rough).trans (add_le_add ?_ le_rfl)
    have hInc : {p : (UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n |
        rough-8*N^3 < ‖dysonPaddedMatrixStarts b p.1‖} ⊆
        {p | N*(‖x‖+N) < ‖dysonPaddedMatrixStarts b p.1‖} :=
      fun p hp => hRough.trans_lt hp
    exact (measureReal_mono hInc).trans
      ((measureReal_matrixStarts_norm_excess_le hn₂ x hs hN.le b).trans hStart)
  obtain ⟨hGap,hWide,hSmall,hOuter,hError⟩ := hScale 1 rough zero_le_one le_rfl le_rfl
  have hTail : 2*(n:ℝ)*Real.exp (-N/(4*1)) ≤ N^(-(D+2)) := hNoise 1 zero_lt_one le_rfl
  let err := (1:ℝ)*(((2*n+1:ℕ):ℝ)/N)*(outer-(rough+10))⁻¹
  have hGhost : N^(C+200) ≤ outer-10-err := by
    have h16 : (16:ℝ) ≤ N^(C+200) := calc
      _ = (4:ℝ)^2 := by norm_num
      _ ≤ N^2 := pow_le_pow_left₀ (by norm_num) hN₄ 2
      _ ≤ _ := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hC₅])
    have hErr : err ≤ 1 := hError.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num))
    dsimp only [outer]
    linarith only [h16,hErr]
  let bad (b : Bool) : Set ((UpperEntries (n+1) × UpperEntries (n+1)) × DysonPaddedBrownianSamples n) :=
    {p | (∃ t k, N^(-100:ℝ) <
      |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|) ∨
      ∃ t k, |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)| < N^(C+200)}
  have hB (b : Bool) : A.real (bad b) ≤ 3*N^(-(D+2)) := by
    have h := R.measureReal_native_or_ghost_bad_le (by norm_num : (0:ℝ≥0)<1) b
      (radius:=10) (noise:=1) (rough:=rough) (by norm_num)
      (by simpa only [show (2:ℝ)*10 = 20 by norm_num] using hGap) hWide zero_lt_one
      (by simpa only [NNReal.coe_one,one_mul,show (2:ℝ)*10 = 20 by norm_num] using hSmall)
      hOuter
    have hInc : bad b ⊆ {p | (∃ t k, err <
        |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|) ∨
        ∃ t k, |R.paddedEndpoint b p t (dysonPaddedGhostRank (center b) k)| < outer-10-err} := by
      rintro p (⟨t,k,hk⟩ | ⟨t,k,hk⟩)
      · exact Or.inl ⟨t,k,hError.trans_lt hk⟩
      · exact Or.inr ⟨t,k,hk.trans_le hGhost⟩
    have hT : 2*(n:ℝ)*Real.exp (-(1^2*N/(4*1))) ≤ N^(-(D+2)) := by
      simpa only [one_pow,one_mul,neg_div] using hTail
    exact ((measureReal_mono hInc).trans h).trans
      ((add_le_add (hp b) hT).trans_eq (by ring))
  have hSix : 6*N^(-(D+2)) ≤ N^(-D) := calc
    _ ≤ N^2*N^(-(D+2)) := mul_le_mul_of_nonneg_right
      (by nlinarith only [hN₄,sq_nonneg (N-4)]) (Real.rpow_nonneg hN.le _)
    _ = _ := by
      rw [← Real.rpow_two,← Real.rpow_add hN,show 2+(-(D+2)) = -D by ring]
  calc
    _ = A.real (⋃ b, bad b) := by
      congr 1
      ext p
      simp [bad]
    _ ≤ ∑ b, A.real (bad b) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _b : Bool, 3*N^(-(D+2)) := Finset.sum_le_sum fun b _ => hB b
    _ = 6*N^(-(D+2)) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]; ring
    _ ≤ _ := hSix


set_option linter.unusedVariables false in
/-- For both arbitrary native centers, the LSY v4 `N^(-100)` uniform
rank-and-time estimate holds on an overwhelmingly likely event for the
actual Gaussian deformation and the independent GOE reference. -/
theorem eventually_measureReal_dysonPaddedPairWindow_original_bad_le (C₀ D : ℝ) :
    let C := max (C₀+3) 5
    ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries (n+1)) (s : ℝ) (hs : s ≤ 1)
      (center : Bool → Fin (n+1)),
      let N := ((n+1:ℕ):ℝ)
      let P := (gaussianFrom x s).prod (goe (n+1))
      ∀ {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q],
      ∀ R : DysonPaddedPairWindow P Q 1 center (2*N^(C+200)) (N^5) dysonPaddedMatrixStarts,
      ‖x‖ ≤ N^C₀ →
      (P.prod Q).real {p | ∃ b t k,
        N^(-100:ℝ) < |R.paddedEndpoint b p t (dysonPaddedRank (center b) k)-R.nativePath b p t k|} ≤ N^(-D) := by
  intro C
  refine (eventually_measureReal_dysonPaddedPairWindow_original_native_or_ghost_bad_le C₀ D).mono ?_
  intro n hn x s hs center N P Q _ R hx
  refine (measureReal_mono ?_).trans (hn x s hs center R hx)
  rintro p ⟨b,t,k,hk⟩
  exact ⟨b,Or.inl ⟨t,k,hk⟩⟩

end LevyProbe
