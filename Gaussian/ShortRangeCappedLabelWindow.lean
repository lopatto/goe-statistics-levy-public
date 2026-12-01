module

public import Gaussian.ShortRangeLabelWindow
public import Gaussian.ShortRangeLabelMeasurability

/-! The fixed-label cap-survival theorem supplies the simultaneous shortened label FTC. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval NNReal Interval

namespace LevyProbe

/-- Left endpoint and additive signal of a labeled shortened window. -/
def shortRangeLabelWindowInput {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ y₀ : Fin n → ℝ) (B F : DysonWindowPath n T) (a : I) :
    (Fin n → ℝ) × DysonWindowPath n T :=
  (dysonInterpolateInitial a.val x₀ y₀,B+dysonWindowSignalPrimitive hT F)

theorem continuous_shortRangeLabelWindowInput {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x₀ y₀ : Fin n → ℝ) (B : DysonWindowPath n T)
    {F : I → DysonWindowPath n T} (hF : Continuous F) :
    Continuous (fun a : I => shortRangeLabelWindowInput hT x₀ y₀ B (F a) a) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact (continuous_subtype_val.mul continuous_const).add
      ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  · exact continuous_const.add
      ((lipschitzWith_dysonWindowSignalPrimitive hT).continuous.comp hF)

theorem measurable_shortRangeLabelWindowInput {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {x₀ y₀ : Ω → Fin n → ℝ}
    (hx₀ : Measurable x₀) (hy₀ : Measurable y₀)
    {B : Ω → DysonWindowPath n T} (hB : Measurable B)
    {F : Ω × I → DysonWindowPath n T} (hF : Measurable F) :
    Measurable (fun p : Ω × I => shortRangeLabelWindowInput hT
      (x₀ p.1) (y₀ p.1) (B p.1) (F p) p.2) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    have ha : Measurable (fun p : Ω × I => p.2.val) := measurable_subtype_coe.comp measurable_snd
    have hx : Measurable (fun p : Ω × I => x₀ p.1 i) :=
      (measurable_pi_apply i).comp (hx₀.comp measurable_fst)
    have hy : Measurable (fun p : Ω × I => y₀ p.1 i) :=
      (measurable_pi_apply i).comp (hy₀.comp measurable_fst)
    exact (ha.mul hx).add ((measurable_const.sub ha).mul hy)
  · exact (hB.comp measurable_fst).add
      ((lipschitzWith_dysonWindowSignalPrimitive hT).continuous.measurable.comp hF)

/-- Fixed-label almost-sure cap survival gives an open full-measure set of safe labels
on one probability-one event. The two endpoint labels survive on that event as well,
so the FTC for the continued family uses the two actual shortened endpoints. -/
theorem ae_exists_shortRangeCappedLabelFTC {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin (n+1) → Finset (Fin (n+1))) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    {N : ℝ} (hN : 0 < N)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hγM : StrictAnti γ)
    {X : (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T}
    {Cap : ℕ → (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T}
    (hX : Measurable X)
    (hCap : ∀ k p, AdditiveDriftWindowSolves hT.le (shortRangeCappedRepulsion J N (γ k))
      p.1 p.2 (Cap k p))
    (hSame : ∀ p {k l}, k ≤ l →
      EqOn (extendDysonWindowPath hT.le (Cap k p)) (extendDysonWindowPath hT.le (Cap l p))
        (Icc 0 (dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (Cap k p))))
    (hUncap : ∀ p k, dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (Cap k p) = T →
      X p = Cap k p ∧ AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N) p.1 p.2 (X p))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {x₀ y₀ : Ω → Fin (n+1) → ℝ} (hx₀ : Measurable x₀) (hy₀ : Measurable y₀)
    {B : Ω → DysonWindowPath (n+1) T} (hB : Measurable B)
    {F F' : Ω × I → DysonWindowPath (n+1) T} (hF : Measurable F) {L : Ω → ℝ≥0}
    (hFL : ∀ᵐ ω ∂P, LipschitzWith (L ω) (fun a : I => F (ω,a)))
    (hDif : ∀ᵐ ω ∂P, ∀ a : I, a.val ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun β : ℝ => F (ω,projIcc 0 1 zero_le_one β)) (F' (ω,a)) a.val) :
    let p (ω : Ω) (a : I) := shortRangeLabelWindowInput hT.le (x₀ ω) (y₀ ω) (B ω) (F (ω,a)) a
    let Z (ω : Ω) (a : I) := X (p ω a)
    let S (ω : Ω) := {a | ∃ k, dysonWindowFirstHit hT.le
      (dysonAdjacentGapBadSet n (γ k)) (Cap k (p ω a)) = T}
    (∀ a : I, ∀ᵐ ω ∂P, a ∈ S ω) →
    ∃ (G : Ω × I → DysonWindowPath (n+1) T) (D : Ω × ℝ → DysonWindowPath (n+1) T),
    Measurable G ∧ Measurable D ∧ ∀ᵐ ω ∂P,
      IsOpen (S ω) ∧ (∀ᵐ a : I, a ∈ S ω) ∧ (0:I) ∈ S ω ∧ (1:I) ∈ S ω ∧
      LipschitzWith ⟨‖x₀ ω-y₀ ω‖+T*(L ω),by positivity⟩ (fun a : I => G (ω,a)) ∧
      EqOn (fun a : I => G (ω,a)) (Z ω) (S ω) ∧
      (∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun β : ℝ => G (ω,projIcc 0 1 zero_le_one β)) (D (ω,a.val)) a.val ∧
        D (ω,a.val) ⟨0,left_mem_Icc.2 hT.le⟩ = x₀ ω-y₀ ω ∧
        ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
          (extendDysonWindowPath hT.le (Z ω a) t) (extendDysonWindowPath hT.le (Z ω a) t))
          (extendDysonWindowPath hT.le (F' (ω,a))) (extendDysonWindowPath hT.le (D (ω,a.val))) (Icc 0 T)) ∧
      ∀ t i, IntervalIntegrable (fun a => D (ω,a) t i) volume 0 1 ∧
        ∫ a in (0:ℝ)..1, D (ω,a) t i = Z ω 1 t i-Z ω 0 t i := by
  intro p Z S hSurv
  let W := {u | ∃ k, dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (Cap k u) = T}
  have hW : IsOpen W ∧ ∀ u ∈ W, AdditiveDriftWindowSolves hT.le
      (shortRangeMaskedDysonRepulsion J N) u.1 u.2 (X u) ∧ ∀ t, StrictMono (X u t) :=
    isOpen_shortRangeWindow_survivors hT J hN hγ hγM hCap hSame hUncap
  have hp : Measurable (fun u : Ω × I => p u.1 u.2) :=
    measurable_shortRangeLabelWindowInput hT.le hx₀ hy₀ hB hF
  have hSMeas : MeasurableSet {u : Ω × I | u.2 ∈ S u.1} := hp hW.1.measurableSet
  have hAE : ∀ᵐ ω ∂P, ∀ᵐ a : I, a ∈ S ω := ae_ae_unitLabel_of_forall_ae hSMeas hSurv
  have hZMeas (a : I) : Measurable (fun ω => Z ω a) :=
    hX.comp (hp.comp (measurable_id.prodMk measurable_const))
  obtain ⟨G,hG,hGmatch⟩ := exists_measurable_shortRangeLabelContinuation hZMeas hSurv
  obtain ⟨D,hD,hDmatch⟩ := exists_measurable_shortRangeLabelDerivative hG
  refine ⟨G,D,hG,hD,?_⟩
  filter_upwards [hAE,hSurv 0,hSurv 1,hFL,hDif,hGmatch] with ω hw h0 h1 hLip hDF hMatch
  have hpC : Continuous (p ω) :=
    continuous_shortRangeLabelWindowInput hT.le (x₀ ω) (y₀ ω) (B ω) hLip.continuous
  have hSOpen : IsOpen (S ω) := hW.1.preimage hpC
  have hSol (a : I) (ha : a ∈ S ω) :
      AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
        (dysonInterpolateInitial a.val (x₀ ω) (y₀ ω))
        (B ω+dysonWindowSignalPrimitive hT.le (F (ω,a))) (Z ω a) :=
    (hW.2 (p ω a) ha).1
  have hSep (a : I) (ha : a ∈ S ω) : ∀ t, StrictMono (Z ω a t) :=
    (hW.2 (p ω a) ha).2
  obtain ⟨Y,E,hY,hEq,_,hOde,hInt⟩ := exists_shortRangeMaskedLabelFTC hT.le J hJ hN.le
    hLip hSOpen hw hSol hSep (fun a _ hi => hDF a hi)
  let q := projIcc (0:ℝ) 1 zero_le_one
  have hGω : (fun a : I => G (ω,a)) = Y := funext (hMatch Y hY.continuous hEq)
  have hGq : (fun b : ℝ => G (ω,q b)) = (fun b : ℝ => Y (q b)) :=
    funext fun b => congrFun hGω (q b)
  have hDEq (a : I) (ha : a ∈ S ω) (hi : a.val ∈ Ioo (0:ℝ) 1) : D (ω,a.val) = E a.val := by
    apply hDmatch
    rw [hGq]
    exact (hOde a ha hi).1
  refine ⟨hSOpen,hw,h0,h1,hGω.symm ▸ hY,hGω.symm ▸ hEq,?_,?_⟩
  · intro a ha hi
    rw [hDEq a ha hi,hGq]
    exact hOde a ha hi
  · intro t i
    have hGood : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), q a ∈ S ω :=
      ae_projIcc_mem_of_ae_unitInterval hSOpen.measurableSet hw
    have hED : (fun a : ℝ => E a t i) =ᵐ[volume.restrict (uIoc (0:ℝ) 1)]
        (fun a => D (ω,a) t i) := by
      rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1),← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [hGood,ae_restrict_mem measurableSet_Ioo] with a ha hi
      have hqa : (q a).val = a := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hi))
      have h := hDEq (q a) ha (hqa.symm ▸ hi)
      rw [hqa] at h
      rw [h]
    refine ⟨(hInt t i).1.congr_ae hED,?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict hED,(hInt t i).2,hEq h0,hEq h1]

end LevyProbe
