module

public import Gaussian.DysonWindowBoundedRestart
public import Gaussian.ShortRangePositionUnbounded
import Mathlib.Tactic.Abel

/-! Position tails on actual capped forced equations, up to their adjacent-gap exits. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Interval NNReal ENNReal

namespace LevyProbe

/-- On a time subinterval, the drift is the capped autonomous part plus the continuous force. -/
theorem AdditiveDriftWindowSolves.sub_eq_forced_integral {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : (Fin n → ℝ) → Fin n → ℝ} (hR : Continuous R) {z : Fin n → ℝ}
    {W F X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT R z (W+dysonWindowSignalPrimitive hT F) X)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (i : Fin n) :
    extendDysonWindowPath hT X b i-extendDysonWindowPath hT X a i =
      (extendDysonWindowPath hT W b i-extendDysonWindowPath hT W a i) +
        ∫ t in a..b, R (extendDysonWindowPath hT X t) i+extendDysonWindowPath hT F t i := by
  let f (t : ℝ) := extendDysonWindowPath hT F t i
  let g (t : ℝ) := R (extendDysonWindowPath hT X t) i
  have hf : Continuous f := (continuous_apply i).comp (continuous_extendDysonWindowPath hT F)
  have hg : Continuous g := (continuous_apply i).comp (hR.comp (continuous_extendDysonWindowPath hT X))
  have hFa (u : ℝ) (hu : u ∈ Icc 0 T) :
      extendDysonWindowPath hT (W+dysonWindowSignalPrimitive hT F) u i =
        extendDysonWindowPath hT W u i+∫ t in (0:ℝ)..u, f t := by
    rw [extendDysonWindowPath_of_mem hT _ hu,extendDysonWindowPath_of_mem hT W hu]
    change W ⟨u,hu⟩ i + (∫ t in (0:ℝ)..u, extendDysonWindowPath hT F t) i = _
    exact congrArg (fun z => W ⟨u,hu⟩ i+z) ((ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm
      ((continuous_extendDysonWindowPath hT F).intervalIntegrable 0 u)).symm
  have h := hX.sub_signal_eq_integral hR ha hb i
  rw [hFa a ha,hFa b hb] at h
  change _ - (_ + (∫ t in (0:ℝ)..b, f t)) - (_ - (_ + (∫ t in (0:ℝ)..a, f t))) =
    (∫ t in a..b, g t) at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)] at h
  change _ = _ + ∫ t in a..b, g t+f t
  rw [intervalIntegral.integral_add (hg.intervalIntegrable a b) (hf.intervalIntegrable a b)]
  linarith only [h]

/-- Add a continuous force primitive to the driving path. -/
def dysonWindowForcedSignal {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (W F : DysonWindowPath n T) :
    DysonWindowPath n T := W+dysonWindowSignalPrimitive hT F

/-- The capped equation with bounded external force has a cap-independent position tail. -/
theorem measure_shortRange_cappedWindow_position_before_exit_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (T : ℝ≥0) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    {N γ σ M L : ℝ} (hN : 0 < N) (hγ : 0 < γ) (hM : 0 ≤ M)
    (z : Ω → Fin (n+1) → ℝ) (W F X : Ω → DysonWindowPath (n+1) T)
    (hX : ∀ w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N γ) (z w)
      (dysonWindowForcedSignal (NNReal.coe_nonneg T) (W w) (F w)) (X w))
    (hXA : ∀ (s : ℝ≥0), Measurable[ℱ s] (fun w => extendDysonWindowPath (NNReal.coe_nonneg T) (X w) s))
    (hFA : ∀ (s : ℝ≥0), Measurable[ℱ s] (fun w => extendDysonWindowPath (NNReal.coe_nonneg T) (F w) s))
    (hW : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → ∀ i, ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) b i-
        extendDysonWindowPath (NNReal.coe_nonneg T) (W w) a i = σ*(B i b w-B i a w))
    (hFor : ∀ w (s : Icc (0:ℝ) (T:ℝ)) i, |F w s i| ≤ M)
    (hInit : ∀ w i, |z w i| ≤ L) {R : ℝ} (hR : 0 < R) :
    let K := 1+M^2+σ^2+((n+1:ℕ):ℝ)/N
    P {w | ∃ t ∈ Ico 0 (dysonWindowFirstHit (NNReal.coe_nonneg T) (dysonAdjacentGapBadSet n γ) (X w)),
      ∃ i, R < |extendDysonWindowPath (NNReal.coe_nonneg T) (X w) t i|} ≤
      ENNReal.ofReal (Real.exp (K*(T:ℝ))*(((n+1:ℕ):ℝ)*(1+L^2))/(1+R^2)) := by
  classical
  intro K
  let x (s : ℝ) (i : Fin (n+1)) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (X w) s i
  let F' (s : ℝ) (i : Fin (n+1)) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (F w) s i
  let cap := shortRangeCappedRepulsion J N γ
  let r (s : ℝ) (i : Fin (n+1)) (w : Ω) := cap (fun j => x s j w) i+F' s i w
  let c (i j : Fin (n+1)) : ℝ := if j ∈ J i then 1 else 0
  let G (s : ℝ) : Set Ω := {w | ∀ i : Fin n, γ ≤ x s i.succ w-x s i.castSucc w}
  let D := N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*γ⁻¹)+M
  have hcap := (lipschitzWith_shortRangeCappedRepulsion J hN hγ).continuous
  have hxA (s : ℝ≥0) (i : Fin (n+1)) : Measurable[ℱ s] (x s i) := (measurable_pi_apply i).comp (hXA s)
  have hfA (s : ℝ≥0) (i : Fin (n+1)) : Measurable[ℱ s] (F' s i) := (measurable_pi_apply i).comp (hFA s)
  have hrA (s : ℝ≥0) (i : Fin (n+1)) : Measurable[ℱ s] (r s i) :=
    ((measurable_pi_apply i).comp (hcap.measurable.comp (hXA s))).add (hfA s i)
  have hxC (w : Ω) (i : Fin (n+1)) : Continuous (fun s => x s i w) :=
    (continuous_apply i).comp (continuous_extendDysonWindowPath (NNReal.coe_nonneg T) (X w))
  have hrC (w : Ω) (i : Fin (n+1)) : Continuous (fun s => r s i w) :=
    ((continuous_apply i).comp (hcap.comp (continuous_extendDysonWindowPath (NNReal.coe_nonneg T) (X w)))).add
      ((continuous_apply i).comp (continuous_extendDysonWindowPath (NNReal.coe_nonneg T) (F w)))
  have hG (s : ℝ≥0) : MeasurableSet[ℱ s] (G s) := by
    have he : G s = ⋂ i : Fin n, {w | γ ≤ x s i.succ w-x s i.castSucc w} := by ext w; simp [G]
    rw [he]
    let _ : MeasurableSpace Ω := ℱ s
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const ((hxA s i.succ).sub (hxA s i.castSucc))
  have hOpen (w : Ω) : IsOpen {s : ℝ | w ∉ G s} := by
    have he : {s : ℝ | w ∉ G s} = ⋃ i : Fin n, {s : ℝ | x s i.succ w-x s i.castSucc w < γ} := by
      ext s
      simp [G,not_le]
    rw [he]
    exact isOpen_iUnion fun i => isOpen_lt ((hxC w i.succ).sub (hxC w i.castSucc)) continuous_const
  have hF' (w : Ω) (i : Fin (n+1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) : |F' s i w| ≤ M := by
    unfold F'
    rw [extendDysonWindowPath_of_mem (NNReal.coe_nonneg T) (F w) hs]
    exact hFor w ⟨s,hs⟩ i
  have hDriftB (w : Ω) (i : Fin (n+1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) : |r s i w| ≤ D := by
    refine (abs_add_le ..).trans (add_le_add ?_ (hF' w i hs))
    have h := (norm_le_pi_norm (cap (fun j => x s j w)) i).trans
      (norm_shortRangeCappedRepulsion_le J hN hγ (fun j => x s j w))
    simpa only [Real.norm_eq_abs] using h
  have hc (i j : Fin (n+1)) : c j i = c i j := by simp only [c,hSym i j]
  have hc₁ (i j : Fin (n+1)) : c i j ≤ 1 := by unfold c; split <;> norm_num
  have hSafe (w : Ω) (s : ℝ) (hs : s ∈ Icc (0:ℝ) (T:ℝ)) (hw : w ∈ G s) :
      (∀ i j, c i j ≠ 0 → x s i w ≠ x s j w) ∧ (∀ i, |F' s i w| ≤ M) ∧
      (∀ i, r s i w = N⁻¹*(∑ j, c i j/(x s i w-x s j w))+F' s i w) := by
    have hPair (i j : Fin (n+1)) (hij : c i j ≠ 0) : γ ≤ |x s i w-x s j w| := by
      apply dysonAdjacentGap_le_abs_pair hγ hw
      intro e
      subst j
      exact hij (ite_eq_right (hNo i))
    refine ⟨fun i j hij he => hγ.not_ge (by simpa only [he,sub_self,abs_zero] using hPair i j hij),
      fun i => hF' w i hs,?_⟩
    intro i
    unfold r cap
    rw [shortRangeCappedRepulsion_apply_eq_sum_mask]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    change c i j*shortRangeCappedReciprocal γ _ = c i j / _
    by_cases h : c i j = 0
    · simp only [h,zero_mul,zero_div]
    · rw [shortRangeCappedReciprocal_eq_inv hγ (hPair i j h),div_eq_mul_inv]
  have hStart (w : Ω) (i : Fin (n+1)) : x 0 i w = z w i := by
    unfold x
    rw [extendDysonWindowPath_of_mem (NNReal.coe_nonneg T) _ (left_mem_Icc.2 (NNReal.coe_nonneg T)),(hX w).initial]
  let E (w : Ω) := ∑ i : Fin (n+1), (1+(x 0 i w)^2)
  have hE (w : Ω) : E w ≤ ((n+1:ℕ):ℝ)*(1+L^2) := by
    calc
      _ ≤ ∑ _ : Fin (n+1), (1+L^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hStart]
        exact add_le_add_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hInit w i) 2) _
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hEI : Integrable E P := by
    have hEM : Measurable E := Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.add (((hxA 0 i).mono (ℱ.le _) le_rfl).pow_const _)
    apply Integrable.of_bound hEM.aestronglyMeasurable (((n+1:ℕ):ℝ)*(1+L^2))
    exact ae_of_all P fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]; exact hE w
  have hInt := integral_mono hEI (integrable_const (((n+1:ℕ):ℝ)*(1+L^2))) hE
  have hEq (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) (i : Fin (n+1)) : ∀ᵐ w ∂P,
      x b i w-x a i w = σ*(B i b w-B i a w) + ∫ s in (a:ℝ)..b, r s i w := by
    filter_upwards [hW a b hab hb i] with w hW
    have h := (hX w).sub_eq_forced_integral hcap
      (show (a:ℝ) ∈ Icc 0 (T:ℝ) from ⟨NNReal.coe_nonneg a,by exact_mod_cast hab.trans hb⟩)
      (show (b:ℝ) ∈ Icc 0 (T:ℝ) from ⟨NNReal.coe_nonneg b,by exact_mod_cast hb⟩) i
    rw [hW] at h
    exact h
  have hTail := measure_shortRange_positions_prefixCrossing_le_unbounded hB T G hG
    (ae_of_all P hOpen) x r F' hxA hrA (ae_of_all P hxC) hrC hN hM hR
    (ae_of_all P fun w i s hs => hDriftB w i hs) hEq c hc hc₁ (ae_of_all P hSafe) hEI
  simp only [Fintype.card_fin] at hTail
  refine (measure_mono ?_).trans (hTail.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro w hw
    obtain ⟨t,ht,hi⟩ := hw
    let A := dysonAdjacentGapBadSet n γ
    let τ := dysonWindowFirstHit (NNReal.coe_nonneg T) A (X w)
    have hτ := dysonWindowFirstHit_mem_Icc (NNReal.coe_nonneg T) (isClosed_dysonAdjacentGapBadSet n γ) (X w)
    refine ⟨t,⟨ht.1,ht.2.le.trans hτ.2⟩,hi,?_⟩
    intro s hs i
    have hh := dysonWindowFirstHit_state_not_mem_before (NNReal.coe_nonneg T)
      (isClosed_dysonAdjacentGapBadSet n γ) (X w) hs.1 (hs.2.trans_lt ht.2)
    exact (lt_of_not_ge fun h => hh ⟨i,h⟩).le
  · simp only [integral_const,probReal_univ,one_smul] at hInt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInt (Real.exp_nonneg _)) (by positivity)

end LevyProbe
