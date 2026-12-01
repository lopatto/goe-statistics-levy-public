module

public import Gaussian.ShortRangeStrictSolutionCaps
public import Gaussian.ShortRangeCanonicalCaps
public import Gaussian.ShortRangeCappedExteriorVariation

/-! The actual adapted shortened paths determine the label variation on any carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval NNReal Interval

namespace LevyProbe

/-- The label derivative and fundamental theorem of calculus use the same
physical shortened paths as the fixed-label adapted estimates. Each actual
strict path agrees almost surely with the universal input-dependent cap selector. -/
theorem ae_exists_shortRangeActualExteriorVariation {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin (n+1) → Finset (Fin (n+1))) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (ext : Finset (Fin (n+1))) {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {x y : Ω → Fin (n+1) → ℝ} (hx : Measurable x) (hy : Measurable y)
    {B : Ω → DysonWindowPath (n+1) T} (hB : Measurable B)
    {Z A : Ω × I → DysonWindowPath (n+1) T} (hZ : Measurable Z)
    {m : Ω × I → C(Icc (0:ℝ) T,ℝ)} (hm : Measurable m)
    {d : Ω × I → ℝ → ℝ} {M : ℝ≥0}
    (hGood : ∀ᵐ ω ∂P, Continuous (fun a : I => Z (ω,a)) ∧
      (∀ a : I, ((dysonInterpolateInitial a.val (x ω) (y ω),B ω),Z (ω,a)) ∈
        dysonWindowSolutionGraph (n+1) hT.le) ∧
      (∀ a : I, ∀ t : Icc (0:ℝ) T, 0 < t.val →
        HasDerivWithinAt (fun b : ℝ => m (ω,projIcc 0 1 zero_le_one b) t)
          (d (ω,a) t.val) (Icc 0 1) a.val) ∧
      (∀ a : I, ContinuousOn (d (ω,a)) (Ioc 0 T)) ∧
      (∀ a : I, ∀ t ∈ Ioc 0 T, ‖d (ω,a) t‖ ≤ M) ∧
      ∀ (a : I) t i, i ∈ ext → ∀ j ∈ Finset.univ \ J i, j ≠ i →
        δ ≤ |Z (ω,a) t i-Z (ω,a) t j|) :
    let F (u : Ω × I) := shortRangeExteriorForcePath J ext N (Z u) (m u)
    let p (ω : Ω) (a : I) := shortRangeLabelWindowInput hT.le (x ω) (y ω) (B ω) (F (ω,a)) a
    let C (ω : Ω) : ℝ≥0 := ⟨(2*N⁻¹*((n+1:ℕ):ℝ)*(δ*δ)⁻¹)*‖x ω-y ω‖+M,by positivity⟩
    (∀ a : I, ∀ᵐ ω ∂P, AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
      (p ω a).1 (p ω a).2 (A (ω,a)) ∧ ∀ t, StrictMono (A (ω,a) t)) →
    ∃ (G : Ω × I → DysonWindowPath (n+1) T) (D : Ω × ℝ → DysonWindowPath (n+1) T)
      (ξ : Ω × I → ℝ → Fin (n+1) → ℝ) (S : Ω → Set I),
      Measurable G ∧ Measurable D ∧
      (∀ a : I, ∀ᵐ ω ∂P, a ∈ S ω ∧ G (ω,a) = A (ω,a)) ∧
      ∀ᵐ ω ∂P,
        IsOpen (S ω) ∧ (∀ᵐ a : I, a ∈ S ω) ∧ (0:I) ∈ S ω ∧ (1:I) ∈ S ω ∧
        LipschitzWith ⟨‖x ω-y ω‖+T*(C ω),by positivity⟩ (fun a : I => G (ω,a)) ∧
        (∀ a ∈ S ω, AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
          (p ω a).1 (p ω a).2 (G (ω,a)) ∧ ∀ t, StrictMono (G (ω,a) t)) ∧
        (∀ a : I, Measurable (ξ (ω,a)) ∧ ContinuousOn (ξ (ω,a)) (Ioc 0 T) ∧
          IntervalIntegrable (ξ (ω,a)) volume 0 T) ∧
        (∀ a : I, ∀ t i, i ∉ ext → ξ (ω,a) t i = 0) ∧
        (∀ a : I, ∀ t ∈ Ioc 0 T, ‖ξ (ω,a) t‖ ≤ C ω) ∧
        (∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
          HasDerivAt (fun b : ℝ => G (ω,projIcc 0 1 zero_le_one b)) (D (ω,a.val)) a.val ∧
          D (ω,a.val) ⟨0,left_mem_Icc.2 hT.le⟩ = x ω-y ω ∧
          ∀ s r : ℝ, 0 < s → r ≤ T →
            ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
              (extendDysonWindowPath hT.le (G (ω,a)) t) (extendDysonWindowPath hT.le (G (ω,a)) t))
              (ξ (ω,a)) (extendDysonWindowPath hT.le (D (ω,a.val))) (Icc s r)) ∧
        ∀ t i, IntervalIntegrable (fun a => D (ω,a) t i) volume 0 1 ∧
          ∫ a in (0:ℝ)..1, D (ω,a) t i = A (ω,1) t i-A (ω,0) t i := by
  intro F p C hActual
  obtain ⟨γ,hγ,hγM,hLim⟩ := exists_dysonCap_sequence
  obtain ⟨X,Cap,hX,_,hSol,hNested⟩ := exists_shortRangeCappedWindowFamily hT.le J hN hγ hγM.antitone
  let S (ω : Ω) : Set I := {a | ∃ k,
    dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (Cap k (p ω a)) = T}
  have hObserve (a : I) : ∀ᵐ ω ∂P, a ∈ S ω ∧ X (p ω a) = A (ω,a) := by
    filter_upwards [hActual a] with ω hw
    obtain ⟨k,hAgree,hSurv⟩ := exists_surviving_shortRangeCap_of_strictSolution hT.le J hN hγ hLim
      hw.1 hw.2 (fun k => hSol k (p ω a))
    exact ⟨⟨k,hSurv⟩,((hNested (p ω a)).2.2 k hSurv).1.trans hAgree⟩
  obtain ⟨G,D,ξ,hG,hD,hVar⟩ := ae_exists_shortRangeCappedExteriorVariation hT J hJ ext hN hδ
    hγ hγM hX hSol (fun u _ _ h => (hNested u).2.1 h)
    (fun u k h => (hNested u).2.2 k h) hx hy hB hZ hm hGood
    (fun a => (hObserve a).mono fun _ h => h.1)
  refine ⟨G,D,ξ,S,hG,hD,?_,?_⟩
  · intro a
    filter_upwards [hObserve a,hVar] with ω hA hG
    exact ⟨hA.1,(hG.2.2.2.2.1 hA.1).trans hA.2⟩
  · filter_upwards [hObserve 0,hObserve 1,hVar] with ω h0 h1 hV
    obtain ⟨hOpen,hAE,h0',h1',_,hL,hSol,hξ,hSupport,hBound,hDer,hFTC⟩ := hV
    refine ⟨hOpen,hAE,h0',h1',hL,hSol,hξ,hSupport,hBound,hDer,?_⟩
    intro t i
    obtain ⟨hI,hEq⟩ := hFTC t i
    refine ⟨hI,?_⟩
    change (∫ a in (0:ℝ)..1, D (ω,a) t i) = X (p ω 1) t i-X (p ω 0) t i at hEq
    rwa [h1.2,h0.2] at hEq

end LevyProbe
