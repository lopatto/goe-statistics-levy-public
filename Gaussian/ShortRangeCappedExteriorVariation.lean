module

public import Gaussian.ShortRangeCappedLabelContinuation
public import Gaussian.ShortRangeExteriorPrimitiveInput
public import Gaussian.ShortRangeJointLabelPrimitiveFTC

/-! Actual shortened trajectories and their parabolic label equation on one probability-one event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval NNReal Interval

namespace LevyProbe

/-- LSY (3.45)–(3.46) and (3.62)–(3.69) on the safe label set. The centered rates
are continuous to the initial time. Their label slopes need only be continuous at
positive times and uniformly bounded. The two endpoints of the Lipschitz family
are the actual shortened endpoints, and their difference is the label integral. -/
theorem ae_exists_shortRangeCappedExteriorVariation {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin (n+1) → Finset (Fin (n+1))) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (ext : Finset (Fin (n+1))) {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ)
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
    {Z : Ω × I → DysonWindowPath (n+1) T} (hZ : Measurable Z)
    {m : Ω × I → C(Icc (0:ℝ) T,ℝ)} (hm : Measurable m)
    {d : Ω × I → ℝ → ℝ} {M : ℝ≥0}
    (hGood : ∀ᵐ ω ∂P,
      Continuous (fun a : I => Z (ω,a)) ∧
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
    let S (ω : Ω) := {a | ∃ k, dysonWindowFirstHit hT.le
      (dysonAdjacentGapBadSet n (γ k)) (Cap k (p ω a)) = T}
    let C (ω : Ω) : ℝ≥0 := ⟨(2*N⁻¹*((n+1:ℕ):ℝ)*(δ*δ)⁻¹)*‖x ω-y ω‖+M,by positivity⟩
    (∀ a : I, ∀ᵐ ω ∂P, a ∈ S ω) →
    ∃ (G : Ω × I → DysonWindowPath (n+1) T) (D : Ω × ℝ → DysonWindowPath (n+1) T)
      (ξ : Ω × I → ℝ → Fin (n+1) → ℝ),
      Measurable G ∧ Measurable D ∧ ∀ᵐ ω ∂P,
      IsOpen (S ω) ∧ (∀ᵐ a : I, a ∈ S ω) ∧ (0:I) ∈ S ω ∧ (1:I) ∈ S ω ∧
      EqOn (fun a : I => G (ω,a)) (fun a : I => X (p ω a)) (S ω) ∧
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
            (extendDysonWindowPath hT.le (G (ω,a)) t) (extendDysonWindowPath hT.le (G (ω,a)) t)) (ξ (ω,a))
              (extendDysonWindowPath hT.le (D (ω,a.val))) (Icc s r)) ∧
      ∀ t i, IntervalIntegrable (fun a => D (ω,a) t i) volume 0 1 ∧
        ∫ a in (0:ℝ)..1, D (ω,a) t i = X (p ω 1) t i-X (p ω 0) t i := by
  classical
  intro F p S C hSurv
  let q := projIcc (0:ℝ) 1 zero_le_one
  let W (u : Ω × I) := dysonWindowSignalPrimitive hT.le (F u)
  let P₀ (ω : Ω) (f : I → ℝ → Fin (n+1) → ℝ) : Prop :=
    (∀ a, Measurable (f a) ∧ ContinuousOn (f a) (Ioc 0 T)) ∧
    (∀ a t i, i ∉ ext → f a t i = 0) ∧
    (∀ a, ∀ t ∈ Ioc 0 T, ‖f a t‖ ≤ C ω) ∧
    ∀ a : I, ∃ hI : IntervalIntegrable (f a) volume 0 T,
      HasDerivWithinAt (fun b : ℝ => W (ω,q b))
        (dysonWindowIntegrableSignalPrimitive hT.le hI) (Icc 0 1) a.val
  have hData : ∀ᵐ ω ∂P, LipschitzWith (C ω) (fun a : I => F (ω,a)) ∧ ∃ f, P₀ ω f := by
    filter_upwards [hGood] with ω h
    obtain ⟨hZC,hFull,hPoint,hCont,hBound,hGap⟩ := h
    exact exists_shortRangeExteriorPrimitiveInput hT J ext hN.le hδ hZC hFull
      (fun a => m (ω,a)) (fun a => d (ω,a)) hPoint hCont hBound hGap
  let v (ω : Ω) : I → ℝ → Fin (n+1) → ℝ :=
    if h : ∃ f, P₀ ω f then Classical.choose h else 0
  let ξ (u : Ω × I) := v u.1 u.2
  have hξ : ∀ᵐ ω ∂P, P₀ ω (fun a => ξ (ω,a)) := by
    filter_upwards [hData] with ω hw
    change P₀ ω (v ω)
    unfold v
    rw [dite_eq_left hw.2]
    exact Classical.choose_spec hw.2
  have hFM : Measurable F := by
    let exterior : DysonWindowPath (n+1) T × C(Icc (0:ℝ) T,ℝ) → DysonWindowPath (n+1) T :=
      fun u => shortRangeExteriorForcePath J ext N u.1 u.2
    have hExterior : Measurable exterior := measurable_shortRangeExteriorForcePath J ext N
    have hInput : Measurable (fun u : Ω × I => (Z u,m u)) := hZ.prodMk hm
    change Measurable (exterior ∘ fun u => (Z u,m u))
    exact Measurable.comp hExterior hInput
  obtain ⟨G,hG,hGS⟩ := ae_exists_shortRangeCappedLabelContinuation hT J hJ hN hγ hγM
    hX hCap hSame hUncap hx hy hB hFM (hData.mono fun _ h => h.1) hSurv
  have hSafe : ∀ᵐ ω ∂P, IsOpen (S ω) ∧ (∀ᵐ a : I, a ∈ S ω) ∧
      LipschitzWith ⟨‖x ω-y ω‖+T*(C ω),by positivity⟩ (fun a : I => G (ω,a)) ∧
      ∀ a ∈ S ω, AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
        (dysonInterpolateInitial a.val (x ω) (y ω)) (B ω+W (ω,a)) (G (ω,a)) ∧
        ∀ t, StrictMono (G (ω,a) t) := by
    filter_upwards [hGS] with ω h
    exact ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩
  have hW₀ (ω : Ω) (a : I) : W (ω,a) ⟨0,left_mem_Icc.2 hT.le⟩ = 0 :=
    intervalIntegral.integral_same
  have hD : ∀ᵐ ω ∂P, ∀ a : I, a.val ∈ Ioo (0:ℝ) 1 →
      ∃ hI : IntervalIntegrable (ξ (ω,a)) volume 0 T,
        AEStronglyMeasurable (ξ (ω,a)) volume ∧ ContinuousOn (ξ (ω,a)) (Ioc 0 T) ∧
        HasDerivWithinAt (fun b : ℝ => W (ω,q b))
          (dysonWindowIntegrableSignalPrimitive hT.le hI) (Icc 0 1) a.val := by
    filter_upwards [hξ] with ω h
    intro a _
    obtain ⟨hI,hE⟩ := h.2.2.2 a
    exact ⟨hI,(h.1 a).1.aestronglyMeasurable,(h.1 a).2,hE⟩
  obtain ⟨D,hDM,hDS⟩ := ae_exists_shortRangeJointLabelPrimitiveFTC hT.le J hJ hN.le
    hG hSafe hW₀ hD
  refine ⟨G,D,ξ,hG,hDM,?_⟩
  filter_upwards [hGS,hξ,hDS] with ω h hF hV
  obtain ⟨hO,hAE,h0,h1,hLip,hEq,hSol⟩ := h
  refine ⟨hO,hAE,h0,h1,hEq,hLip,hSol,?_,hF.2.1,hF.2.2.1,hV.1,?_⟩
  · intro a
    exact ⟨(hF.1 a).1,(hF.1 a).2,(hF.2.2.2 a).choose⟩
  · intro t i
    obtain ⟨hI,hEq'⟩ := hV.2 t i
    have hRight : G (ω,1) = X (p ω 1) := hEq h1
    have hLeft : G (ω,0) = X (p ω 0) := hEq h0
    rw [hRight,hLeft] at hEq'
    exact ⟨hI,hEq'⟩

end LevyProbe
