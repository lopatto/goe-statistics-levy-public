module

public import Gaussian.ShortRangeCappedSurvival
public import Gaussian.ShortRangeJointAdaptedCaps
public import Gaussian.ShortRangeUncappedAdapted
public import Gaussian.ShortRangeCappedWindowOpen

/-! A jointly measurable solution of the uncapped shortened equation for an augmented Brownian past. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace LevyProbe

/-- The measurable uncapped path selector is adapted at each fixed label, and
solves the exact masked reciprocal equation almost surely at that label. -/
theorem exists_shortRange_augmentedUncappedAdapted
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
    {n : ℕ} {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsFilteredPreBrownianReal (dysonAugmentedFiltration P m hm) (B i) P)
    {T : ℝ≥0} (hTpos : 0 < T) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (hAdj : ∀ i : Fin n, i.succ ∈ J i.castSucc) {N σ₀ : ℝ} (hN : 0 < N)
    (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k) (hγM : StrictAnti γ) (hLim : Tendsto γ atTop (𝓝 0))
    {z : Ω × A → Fin (n+1) → ℝ} {W : Ω → DysonWindowPath (n+1) T}
    {d : Ω × A → ℝ → Fin (n+1) → ℝ}
    (hd : ∀ p, IntervalIntegrable (d p) volume 0 T)
    (hc : ∀ (q : ℝ≥0), 0 < q → q ≤ T → ∀ p, ContinuousOn (d p) (Icc (q:ℝ) T))
    (hz : Measurable z) (hWm : Measurable W)
    (hΦ : Measurable (fun p => dysonWindowIntegrableSignalPrimitive (NNReal.coe_nonneg T) (hd p)))
    (hz₀ : ∀ a, Measurable[dysonAugmentedFiltration P m hm 0] (fun w => z (w,a)))
    (hWA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[dysonAugmentedFiltration P m hm r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (W w)))
    (hΦA : ∀ a (r : ℝ≥0) (hr : r ≤ T), Measurable[dysonAugmentedFiltration P m hm r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr)
        (dysonWindowIntegrableSignalPrimitive (NNReal.coe_nonneg T) (hd (w,a)))))
    (hW : ∀ (r : ℝ≥0), r ≤ T → ∀ i, ∀ᵐ w ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W w) r i = σ₀*B i r w)
    (hFA : ∀ a (q : ℝ≥0) (hq : 0 < q) (hqT : q ≤ T) (r : ℝ≥0) (hr : (r:ℝ) ≤ (T:ℝ)-(q:ℝ)),
      Measurable[dysonAugmentedFiltration P m hm (q+r)] (fun w => restrictDysonWindowPath hr
        (dysonWindowRestartForce (show (q:ℝ) ≤ T by exact_mod_cast hqT) (hc q hq hqT (w,a)))))
    (hJoint : ∀ (K : Finset (Fin (n+1))) (q a b : ℝ≥0) (hab : a ≤ b),
      let Δ (w : Ω) (i : K) := σ₀*(B i.val (q+b) w-B i.val (q+a) w)
      HasLaw Δ (Measure.pi fun _ : K => gaussianReal 0
        ⟨(2/N)*((b:ℝ)-(a:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))⟩) P ∧
      Indep (MeasurableSpace.comap Δ inferInstance) (dysonAugmentedFiltration P m hm (q+a)) P)
    (hzOrd : ∀ a, ∀ᵐ w ∂P, StrictMono (z (w,a))) :
    let hT := NNReal.coe_nonneg T
    let S (p : Ω × A) := W p.1+dysonWindowIntegrableSignalPrimitive hT (hd p)
    ∃ X : Ω × A → DysonWindowPath (n+1) T,
      Measurable X ∧
      (∀ a (r : ℝ≥0) (hr : r ≤ T), Measurable[dysonAugmentedFiltration P m hm r] (fun w =>
        restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X (w,a)))) ∧
      ∀ a, ∀ᵐ w ∂P,
        AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) (z (w,a)) (S (w,a)) (X (w,a)) ∧
        ∀ t, StrictMono (X (w,a) t) := by
  intro hT S
  let ℱ := dysonAugmentedFiltration P m hm
  have hSM : Measurable S := (hWm.comp measurable_fst).add hΦ
  have hSPrefix (a : A) (r : ℝ≥0) (hr : r ≤ T) :
      Measurable[ℱ r] (fun w =>
        restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (S (w,a))) :=
    (hWA r hr).add (hΦA a r hr)
  obtain ⟨X,Cap,hX,_,hEq,hNested,hCap⟩ :=
    exists_shortRange_jointAdaptedCaps (ℱ:=ℱ) J hN hγ hγM.antitone hz hSM hz₀ hSPrefix
  have hEval (a : A) (q : ℝ≥0) (hq : q ≤ T) (k : ℕ) :
      Measurable[ℱ q] (fun w => Cap k (w,a) ⟨q,NNReal.coe_nonneg q,by exact_mod_cast hq⟩) :=
    (ContinuousMap.measurable_eval (⟨q,NNReal.coe_nonneg q,le_rfl⟩ : Icc (0:ℝ) (q:ℝ))).comp
      (hCap k a q hq)
  have hSurv (a : A) : ∀ᵐ w ∂P, ∃ k,
      dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (Cap k (w,a)) = T :=
    ae_shortRange_cappedFamily_survives hB hTpos J hSym hNo hAdj hN γ hγ hγM.antitone hLim
      (fun w => z (w,a)) W (fun k w => Cap k (w,a)) (fun w => d (w,a))
      (fun w => hd (w,a)) (fun q hq hqT w => hc q hq hqT (w,a)) (fun k w => hEq k (w,a))
      hWA hW (hEval a) (hFA a) hJoint (hzOrd a)
      (fun w => (hNested (w,a)).1) (fun hkl w => (hNested (w,a)).2.1 hkl)
  refine ⟨X,hX,?_,?_⟩
  · intro a
    exact measurable_dysonAugmentedPast_uncapped_shortened_prefix m γ
      (X:=fun w => X (w,a)) (Cap:=fun k w => Cap k (w,a))
      (hX.comp (measurable_id.prodMk measurable_const)) (fun k => hCap k a)
      (fun w _ _ h => (hNested (w,a)).2.1 h)
      (fun w k h => ((hNested (w,a)).2.2 k h).1) (hSurv a)
  · intro a
    filter_upwards [hSurv a] with w hw
    obtain ⟨k,hk⟩ := hw
    obtain ⟨hEq,hSol⟩ := (hNested (w,a)).2.2 k hk
    refine ⟨hSol,?_⟩
    have hSafe := shortRangeCappedWindow_strict_safe_of_survival
      (show 0 < (T:ℝ) by exact_mod_cast hTpos) (hγM (Nat.lt_succ_self k))
      (by simpa only [hk] using (hNested (w,a)).2.1 (Nat.le_succ k)) hk
    intro t
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    have hh := (hNested (w,a)).2.1 (Nat.le_succ k)
      (show t.val ∈ Icc 0 _ by rw [hk]; exact t.property)
    rw [extendDysonWindowPath_of_mem hT _ t.property,extendDysonWindowPath_of_mem hT _ t.property] at hh
    rw [hEq,hh]
    apply sub_pos.1
    exact (hγ (k+1)).trans (lt_of_not_ge fun hle => hSafe t ⟨i,hle⟩)

end LevyProbe
