module

public import Gaussian.SchurFluctuationAveragingNativeProbability
public import Gaussian.SchurFluctuationAveragingEnvelopeMoments
public import Gaussian.SchurFluctuationAveragingArbitraryGood
import Gaussian.SchurFluctuationAveragingMaskBudgets
import Gaussian.GOEConditioning
import Gaussian.GOEStart

/-! Verify the sharp high Schur moments on the actual Gaussian spectral grid. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace LevyProbe

/-- Each fixed even order has the sharp Schur moment on a supplied stable rectangle. -/
theorem exists_stableGaussianSchurMoments {δ A : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    (p : ℕ) (hp : 0 < p) : ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (E₀ r s : ℝ), StableGaussianTraceWindow δ A u E₀ r s →
        GaussianTraceGridSchurBound δ A p K u E₀ r s := by
  let H := 1/(16*A^2)
  let c := 1/A
  let b := min 1 (c/(A*(1+(4*A^2)^2)))
  let R := min (c/4) (b*c/4)
  let C := 4*(1+1/c)+200000*Real.sqrt (A+R+2)/c+2/c
  let D := 8*A/b
  let m := 2*p
  let m₀ := m+1
  let Θ := 64/Real.sqrt c
  let C₀ := Real.sqrt (A+R+2*(m₀ : ℝ))+(2 : ℝ)^(m₀+1)*(m₀ : ℝ)^(m₀+1)
  let F := 4*Real.exp 1*(m.factorial : ℝ)*200000*(C₀+(2 : ℝ)^m)
  let K := (m : ℝ)*(2 : ℝ)^m*F*A*Θ/c
  have hA₀ := zero_lt_one.trans hA
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ 1 := (div_le_one hA₀).2 hA.le
  have hb : 0 < b := by unfold b; exact lt_min zero_lt_one (by positivity)
  have hR : 0 < R := by unfold R; exact lt_min (by positivity) (by positivity)
  have hC : 0 ≤ C := by unfold C; positivity
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    apply (div_le_one (by positivity)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  have hm : 0 < m := Nat.mul_pos (by decide) hp
  have hm₀ : 1 ≤ (m₀ : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_succ (Nat.zero_le m))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hΘ : 1 ≤ Θ := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hc)).2
    rw [one_mul]
    exact (Real.sqrt_le_one.mpr hc₁).trans (by norm_num)
  have hΘ₀ : 0 < Θ := zero_lt_one.trans_le hΘ
  have hK : 0 < K := by unfold K F; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gaussianFrom_weakDiagonal_on_stableGrid hδ hδ₄ hA,
    eventually_weakDiagonal_mesh_budgets hδ hδ₄ hH hR hA₀ hb hC,
    eventually_gaussian_mixed_mask_budgets hδ hδ₄ hc
      (B := 2*(D/c+1)*C) (by unfold D; positivity) m₀,
    eventually_nativeSchurGood_compl_budget (((m+2)*m : ℕ) : ℝ),
    eventually_ge_atTop (1 : ℕ)]
    with n hWeak hBudget hMask hExp hn₁
  intro u E₀ r s hStart a k w
  let M := n^5
  let floor := (n : ℝ)^(4*δ-1)
  let E := fun a : Fin (M+1) => intervalGridPoint (E₀-r/2) (E₀+r/2) M a
  let η := fun k : Fin (M+1) => bulkMeshHeight floor H M k
  let d := fun i => symmetricFill u i i
  have hr := hStart.radius_pos
  have hs := hStart.time_pos
  have hDiag := hStart.diagonal
  let N := (n : ℝ)
  let L := Real.log n
  let ep := E a
  let ht := η k
  let Q := N*ht
  let ξ := C*L^2/Real.sqrt Q
  let mfc := freeStieltjes u s ep ht
  let ϕ := Real.sqrt (256*L^2/c/Q)
  let θ := 4*ϕ
  let P := ((M : ℝ)+1)^2*N*4*Real.exp (-L^2)
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hn : 0 < n := Nat.succ_le_iff.mp hn₁
  have hN : 0 < N := Nat.cast_pos.mpr hn
  obtain ⟨hFloor,hFloorH,hL,_,_,_,hRates⟩ := hBudget
  have hM : 0 < M := pow_pos hn _
  have hηMem := bulkMeshHeight_mem_Icc hFloorH hM (Nat.le_of_lt_succ k.isLt)
  have hη₁ : ht ≤ 1 := hηMem.2.trans hH₁
  have he : ep ∈ Icc (E₀-r/2) (E₀+r/2) :=
    intervalGridPoint_mem_Icc (by linarith only [hr]) hM a
  obtain ⟨hη,hNη,hDiagBudget,hSmall₁,hSmall₂,hAbsorbBudget⟩ := hMask.2 ht hηMem.1
  have hQ : 0 < Q := mul_pos hN hη
  have hSQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  have hϕ : 0 ≤ ϕ := Real.sqrt_nonneg _
  have hθ₁ : θ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hm₀ hϕ
    change 8*(m₀ : ℝ)*ϕ ≤ 1 at hSmall₁
    unfold θ
    linarith only [h,hSmall₁]
  have hθForm : θ = Θ*L/Real.sqrt Q := by
    unfold θ ϕ Θ
    rw [show 256*L^2/c/Q = (16*L)^2/(c*Q) by ring,
      Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),Real.sqrt_mul hc.le]
    field_simp [(Real.sqrt_pos.2 hc).ne',hSQ.ne'] <;> ring
  have hθ : (Real.sqrt Q)⁻¹ ≤ θ := by
    rw [hθForm,← one_div]
    apply div_le_div_of_nonneg_right _ hSQ.le
    simpa only [one_mul] using mul_le_mul hΘ hL zero_le_one (zero_le_one.trans hΘ)
  have hθ₀ : 0 < θ := (inv_pos.mpr hSQ).trans_le hθ
  obtain ⟨hLow,hUp,_,_⟩ := hStart.stable ep ht he hηMem
  obtain ⟨_,_,hNear⟩ := hRates ht hηMem.1
  have hNearR : D*ξ ≤ R := hNear.trans (by linarith only [hR])
  have hηw : ht ≤ w.im := by
    change ht ≤ (subordinatePoint u s ep ht).im
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs.le (hc.le.trans hLow))
  have hw := hη.trans_le hηw
  have hcw : c*s ≤ w.im := by
    change c*s ≤ (subordinatePoint u s ep ht).im
    rw [subordinatePoint_im]
    linarith only [hη,mul_le_mul_of_nonneg_right hLow hs.le]
  have hAbsorb : 2*(16*L^2*s/Q)/w.im ≤ 1/2 := by
    calc
      _ = (2*(16*L^2/c/Q))*(c*s/w.im) := by field_simp [hc.ne',hQ.ne',hw.ne']
      _ ≤ (2*(16*L^2/c/Q))*1 := mul_le_mul_of_nonneg_left
        ((div_le_one hw).2 hcw) (by positivity)
      _ ≤ _ := by simpa only [mul_one] using hAbsorbBudget
  obtain ⟨_,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs.le hη
  have hWT : (stieltjesVector d w).im ≤ A := by
    change (stieltjesVector (fun i => symmetricFill u i i) (subordinatePoint u s ep ht)).im ≤ A
    rw [hFix]
    exact hUp
  let g := inversePole d w
  let G : Set (UpperEntries n) :=
    {y | ‖traceResolvent y ep ht-mfc‖ ≤ D*ξ ∧
      ∀ i, ‖diagonalResolvent y i ep ht-g i‖ ≤ (g i).im/4} ∩ gaussianLinearWardGood s ep ht L
  have hG : MeasurableSet G := by
    refine MeasurableSet.inter ?_ (measurableSet_gaussianLinearWardGood hη.ne')
    have hTr : MeasurableSet {y : UpperEntries n | ‖traceResolvent y ep ht-mfc‖ ≤ D*ξ} :=
      measurableSet_le (((continuous_traceResolvent ep ht hη.ne').sub continuous_const).norm.measurable)
        measurable_const
    have hDi : MeasurableSet {y : UpperEntries n | ∀ i,
        ‖diagonalResolvent y i ep ht-g i‖ ≤ (g i).im/4} := by
      have heq : {y : UpperEntries n | ∀ i,
          ‖diagonalResolvent y i ep ht-g i‖ ≤ (g i).im/4} =
          ⋂ i, {y : UpperEntries n | ‖diagonalResolvent y i ep ht-g i‖ ≤ (g i).im/4} := by
        ext y; simp
      rw [heq]
      exact MeasurableSet.iInter fun i => measurableSet_le
        (((continuous_resolventEntry i i ep ht hη.ne').sub continuous_const).norm.measurable)
        measurable_const
    exact hTr.inter hDi
  let U : Set (UpperEntries n) := {y |
    D*ξ < ‖traceResolvent y ep ht-mfc‖ ∨
      ∃ i, (2*(D/c+1))*ξ*(g i).im < ‖diagonalResolvent y i ep ht-g i‖}
  have hU : μ.real U ≤ P := by
    refine (measureReal_mono ?_).trans
      (hWeak u E₀ r s hStart)
    intro y hy
    refine ⟨a,k,?_⟩
    change D*ξ < ‖traceResolvent y ep ht-mfc‖ ∨
      ∃ i, (2*(8*A/(b*c)+1))*ξ*(g i).im < ‖diagonalResolvent y i ep ht-g i‖
    rw [← div_div]
    exact hy
  have hDG (i : Fin n) : 0 ≤ (g i).im := by
    change 0 ≤ (inversePole d w i).im
    rw [inversePole_im_eq_height_mul_normSq]
    exact mul_nonneg hw.le (Complex.normSq_nonneg _)
  have hBad : μ.real Gᶜ ≤ (N^((m+2)*m))⁻¹ := by
    have hSub : Gᶜ ⊆ U ∪ (gaussianLinearWardGood s ep ht L)ᶜ := by
      intro y hy
      by_contra hNot
      apply hy
      refine ⟨⟨le_of_not_gt (fun h => hNot (Or.inl (Or.inl h))),?_⟩,
        not_not.mp (fun h => hNot (Or.inr h))⟩
      intro i
      refine (le_of_not_gt (fun h => hNot (Or.inl (Or.inr ⟨i,h⟩)))).trans ?_
      have hDi : (2*(D/c+1))*ξ ≤ 1/4 := by
        calc
          _ = (2*(D/c+1)*C)*L^2/Real.sqrt Q := by unfold ξ; ring
          _ ≤ _ := hDiagBudget
      simpa only [div_eq_mul_inv,one_mul,mul_comm] using mul_le_mul_of_nonneg_right hDi (hDG i)
    have hLinear := measureReal_gaussianLinearWardGood_compl_le u hDiag hs ep hη (zero_le_one.trans hL)
    refine ((measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
      (add_le_add hU hLinear))).trans ?_
    calc
      _ ≤ (((M : ℝ)+1)^2*N+N^2+N+1)*4*Real.exp (-L^2) := by
        unfold P
        exact (show ((M : ℝ)+1)^2*N*4*Real.exp (-L^2)+N^2*4*Real.exp (-L^2) =
          (((M : ℝ)+1)^2*N+N^2)*4*Real.exp (-L^2) by ring).trans_le
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith only [hN.le]) (by norm_num)) (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [Real.rpow_neg hN.le,Real.rpow_natCast] at hExp
        exact hExp
  have hGood (y : UpperEntries n) (hy : y ∈ G) (i : Fin n) (S T : Finset (Fin n))
      (hCard : (S ∪ T).card ≤ m) (hi : i ∉ S ∪ T) (hDis : Disjoint S T) :
      ‖alternatingSchurCoefficient y i S T ep ht‖ ≤ C₀*Real.sqrt (N/ht)*θ^T.card := by
    have hS : S.card ≤ m := (Finset.card_le_card Finset.subset_union_left).trans hCard
    have hT : T.card ≤ m := (Finset.card_le_card Finset.subset_union_right).trans hCard
    have hiS : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
    have hiT : i ∉ T := fun h => hi (Finset.mem_union_right _ h)
    have hSm : (insert i S).card ≤ m₀ := by
      rw [Finset.card_insert_of_notMem hiS]
      exact Nat.succ_le_succ hS
    by_cases hzT : T = ∅
    · subst T
      simp only [alternatingSchurCoefficient,Finset.powerset_empty,Finset.sum_singleton,
        Finset.card_empty,pow_zero,one_smul,Finset.union_empty,mul_one]
      have h := norm_excludedSchurCoefficient_le_of_trace_near y i S ep ht hη hNη m₀ hSm
        hA₀.le hR.le mfc hUp (hy.1.1.trans hNearR)
      refine h.trans ?_
      rw [Real.sqrt_mul (by positivity),mul_comm (Real.sqrt (N/ht))]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
    · have h := norm_alternatingSchurCoefficient_le_scaled_of_gaussianLinearWardGood
        u y hs hη hc hc₁ hL w hw hcw m₀ i S T hSm (hT.trans (Nat.le_succ m)) hDis.symm hiT
        (Finset.nonempty_iff_ne_empty.2 hzT) hSmall₁ hSmall₂ hy.1.2 hAbsorb hy.2
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (pow_nonneg hθ₀.le _))
  let B := F*s/Real.sqrt Q
  have hB : 0 < B := by unfold B F; positivity
  have hMoment := integral_norm_pow_weightedGaussianSchurPoleSum_le_of_mixedFactorMoments
    hn u hDiag hs.le ep ht hη d hηw hNη hA.le hB hθ₀ hθ₁ hWT hθ hp
    (fun i S T conjugate hCard hi hDis => by
      have hT : T.card ≤ m := (Finset.card_le_card Finset.subset_union_right).trans hCard
      exact integral_norm_pow_gaussianSchurFluctuation_le_of_FrobeniusEnvelope hn u hDiag
        i hs.le S T ep ht hη hη₁ hNη hm m hT conjugate G hG hC₀ hθ hθ₁
        (fun y hy => hGood y hy i S T hCard hi hDis) hBad)
  have hRatio : s/w.im ≤ c⁻¹ := (div_le_iff₀ hw).2 (by
    have h := mul_le_mul_of_nonneg_left hcw (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h)
  have hScale : (m : ℝ)*((2 : ℝ)^m*B)*(A*θ/w.im) ≤ K*L/Q := by
    rw [hθForm]
    unfold B
    calc
      _ = ((m : ℝ)*(2 : ℝ)^m*F*A*Θ*L)*(s/w.im)/(Real.sqrt Q)^2 := by
        field_simp [hSQ.ne',hw.ne'] <;> ring
      _ = ((m : ℝ)*(2 : ℝ)^m*F*A*Θ*L)*(s/w.im)/Q := by rw [Real.sq_sqrt hQ.le]
      _ ≤ ((m : ℝ)*(2 : ℝ)^m*F*A*Θ*L)*c⁻¹/Q := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRatio (by positivity)) hQ.le
      _ = _ := by unfold K; ring
  exact hMoment.trans (pow_le_pow_left₀ (by positivity) hScale m)

/-- For `universalityperturbation2`, the actual Gaussian Schur average has
microscopic moments at every fixed positive even order on the native grid. -/
theorem exists_nativeGaussianSchurMoments {δ A : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    (p : ℕ) (hp : 0 < p) : ∃ K > 0, NativeGaussianSchurMoments δ A p K := by
  obtain ⟨K,hK,hMoment⟩ := exists_stableGaussianSchurMoments hδ hδ₄ hA p hp
  refine ⟨K,hK,?_⟩
  dsimp [NativeGaussianSchurMoments]
  filter_upwards [hMoment,eventually_stableGaussianTraceWindow_of_regularAt hδ hA] with n hMom hStart
  intro u E₀ r η₀ s hr hr₁ hη₀ hScale hRegular hs₀ hs₁ hDiag
  exact hMom u E₀ r s (hStart u E₀ r η₀ s hr hr₁ hη₀ hScale hRegular hs₀ hs₁ hDiag)

/-- The sharp actual Gaussian trace law on any stable closed rectangle,
without a lower bound on the Gaussian interpolation time. -/
theorem eventually_gaussianFrom_traceResponse_arbitraryPowerTail_on_stableWindow
    {δ A ε q : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A)
    (hε : 0 < ε) (hq : 0 ≤ q) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r s : ℝ),
      StableGaussianTraceWindow δ A u E₀ r s →
      (gaussianFrom u s).real {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
        ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
          W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-freeStieltjes u s E η‖} ≤
        (n : ℝ)^(-q) :=
  eventually_gaussianFrom_traceResponse_arbitraryPowerTail_of_gridMoments hδ hδ₄ hA hε hq
    (fun _ => StableGaussianTraceWindow δ A) (Eventually.of_forall fun _ _ _ _ _ h => h)
    (exists_stableGaussianSchurMoments hδ hδ₄ hA)

/-- For `universalityperturbation2`, the Gaussian trace is microscopically
close to the free convolution trace simultaneously over the native spectral
rectangle, with any prescribed polynomial failure probability. -/
theorem eventually_gaussianFrom_traceResponse_arbitraryPowerTail {δ A ε q : ℝ}
    (hδ : 0 < δ) (hδ₄ : δ < 1/4) (hA : 1 < A) (hε : 0 < ε) (hq : 0 ≤ q) :
    let H := 1/(16*A^2)
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (gaussianFrom u s).real {y | ∃ E ∈ Icc (E₀-r/2) (E₀+r/2),
        ∃ η ∈ Icc ((n : ℝ)^(4*δ-1)) H,
          W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-freeStieltjes u s E η‖} ≤
        (n : ℝ)^(-q) :=
  eventually_gaussianFrom_traceResponse_arbitraryPowerTail_of_nativeMoments
    hδ hδ₄ hA hε hq (exists_nativeGaussianSchurMoments hδ hδ₄ hA)

end LevyProbe
