module

public import Gaussian.ShortRangeCappedLabelWindow

/-! A jointly measurable ordered-window continuation from fixed-label cap survival. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval NNReal

namespace LevyProbe

/-- Fixed-label survival and uniform Lipschitz forcing give one jointly measurable
Lipschitz family agreeing with both uncapped endpoint solutions. The family solves
the ordered shortened equation on an open full-measure set of labels. -/
theorem ae_exists_shortRangeCappedLabelContinuation {n : ℕ} {T : ℝ} (hT : 0 < T)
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
    {x y : Ω → Fin (n+1) → ℝ} (hx : Measurable x) (hy : Measurable y)
    {B : Ω → DysonWindowPath (n+1) T} (hB : Measurable B)
    {F : Ω × I → DysonWindowPath (n+1) T} (hF : Measurable F) {L : Ω → ℝ≥0}
    (hFL : ∀ᵐ ω ∂P, LipschitzWith (L ω) (fun a : I => F (ω,a))) :
    let p (ω : Ω) (a : I) := shortRangeLabelWindowInput hT.le (x ω) (y ω) (B ω) (F (ω,a)) a
    let Z (ω : Ω) (a : I) := X (p ω a)
    let S (ω : Ω) := {a | ∃ k, dysonWindowFirstHit hT.le
      (dysonAdjacentGapBadSet n (γ k)) (Cap k (p ω a)) = T}
    (∀ a : I, ∀ᵐ ω ∂P, a ∈ S ω) →
    ∃ G : Ω × I → DysonWindowPath (n+1) T, Measurable G ∧ ∀ᵐ ω ∂P,
      IsOpen (S ω) ∧ (∀ᵐ a : I, a ∈ S ω) ∧ (0:I) ∈ S ω ∧ (1:I) ∈ S ω ∧
      LipschitzWith ⟨‖x ω-y ω‖+T*(L ω),by positivity⟩ (fun a : I => G (ω,a)) ∧
      EqOn (fun a : I => G (ω,a)) (Z ω) (S ω) ∧
      ∀ a ∈ S ω, AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
        (p ω a).1 (p ω a).2 (G (ω,a)) ∧ ∀ t, StrictMono (G (ω,a) t) := by
  intro p Z S hSurv
  let W := {u | ∃ k, dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (Cap k u) = T}
  have hW : IsOpen W ∧ ∀ u ∈ W, AdditiveDriftWindowSolves hT.le
      (shortRangeMaskedDysonRepulsion J N) u.1 u.2 (X u) ∧ ∀ t, StrictMono (X u t) :=
    isOpen_shortRangeWindow_survivors hT J hN hγ hγM hCap hSame hUncap
  have hp : Measurable (fun u : Ω × I => p u.1 u.2) :=
    measurable_shortRangeLabelWindowInput hT.le hx hy hB hF
  have hSMeas : MeasurableSet {u : Ω × I | u.2 ∈ S u.1} := hp hW.1.measurableSet
  have hAE : ∀ᵐ ω ∂P, ∀ᵐ a : I, a ∈ S ω := ae_ae_unitLabel_of_forall_ae hSMeas hSurv
  have hZMeas (a : I) : Measurable (fun ω => Z ω a) :=
    hX.comp (hp.comp (measurable_id.prodMk measurable_const))
  obtain ⟨G,hG,hGmatch⟩ := exists_measurable_shortRangeLabelContinuation hZMeas hSurv
  refine ⟨G,hG,?_⟩
  filter_upwards [hAE,hSurv 0,hSurv 1,hFL,hGmatch] with ω hw h0 h1 hLip hMatch
  have hpC : Continuous (p ω) :=
    continuous_shortRangeLabelWindowInput hT.le (x ω) (y ω) (B ω) hLip.continuous
  have hSOpen : IsOpen (S ω) := hW.1.preimage hpC
  have hSol (a : I) (ha : a ∈ S ω) :
      AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
        (dysonInterpolateInitial a.val (x ω) (y ω))
        (B ω+dysonWindowSignalPrimitive hT.le (F (ω,a))) (Z ω a) :=
    (hW.2 (p ω a) ha).1
  have hSep (a : I) (ha : a ∈ S ω) : ∀ t, StrictMono (Z ω a t) := (hW.2 (p ω a) ha).2
  obtain ⟨Y,hY,hEq⟩ := exists_lipschitz_shortRangeMaskedInterpolation_of_ae hT.le J hJ hN.le
    hLip hw hSol hSep
  have hGω : (fun a : I => G (ω,a)) = Y := funext (hMatch Y hY.continuous hEq)
  refine ⟨hSOpen,hw,h0,h1,hGω.symm ▸ hY,hGω.symm ▸ hEq,?_⟩
  intro a ha
  rw [congrFun hGω a,hEq ha]
  exact hW.2 (p ω a) ha

end LevyProbe
