module

public import Gaussian.ShortRangeLabelPrimitiveDerivative
public import Gaussian.ShortRangeLabelMeasurability
public import Gaussian.ShortRangeLabelFTC

/-! Jointly Borel shortened variations and their endpoint FTC. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval NNReal Interval

namespace LevyProbe

/-- The time-primitive derivative yields a jointly measurable label derivative.
Its exact positive-time parabolic equation holds on the open safe label set,
and its integral gives the endpoint path difference. -/
theorem ae_exists_shortRangeJointLabelPrimitiveFTC {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) {N : ℝ} (hN : 0 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x y : Ω → Fin n → ℝ} {B : Ω → DysonWindowPath n T}
    {Y W : Ω × I → DysonWindowPath n T} (hY : Measurable Y)
    {S : Ω → Set I} {L : Ω → ℝ≥0}
    (hSafe : ∀ᵐ ω ∂P, IsOpen (S ω) ∧ (∀ᵐ a : I, a ∈ S ω) ∧
      LipschitzWith (L ω) (fun a : I => Y (ω,a)) ∧
      ∀ a ∈ S ω, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
        (dysonInterpolateInitial a.val (x ω) (y ω)) (B ω+W (ω,a)) (Y (ω,a)) ∧
        ∀ t, StrictMono (Y (ω,a) t))
    (hW₀ : ∀ ω a, W (ω,a) ⟨0,left_mem_Icc.2 hT⟩ = 0)
    {ξ : Ω × I → ℝ → Fin n → ℝ}
    (hDif : ∀ᵐ ω ∂P, ∀ a : I, a.val ∈ Ioo (0:ℝ) 1 →
      ∃ hI : IntervalIntegrable (ξ (ω,a)) volume 0 T,
        AEStronglyMeasurable (ξ (ω,a)) volume ∧ ContinuousOn (ξ (ω,a)) (Ioc 0 T) ∧
        HasDerivWithinAt (fun b : ℝ => W (ω,projIcc 0 1 zero_le_one b))
          (dysonWindowIntegrableSignalPrimitive hT hI) (Icc 0 1) a.val) :
    ∃ D : Ω × ℝ → DysonWindowPath n T, Measurable D ∧ ∀ᵐ ω ∂P,
      (∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun b : ℝ => Y (ω,projIcc 0 1 zero_le_one b)) (D (ω,a.val)) a.val ∧
        D (ω,a.val) ⟨0,left_mem_Icc.2 hT⟩ = x ω-y ω ∧
        ∀ s r : ℝ, 0 < s → r ≤ T →
          ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
            (extendDysonWindowPath hT (Y (ω,a)) t) (extendDysonWindowPath hT (Y (ω,a)) t)) (ξ (ω,a))
              (extendDysonWindowPath hT (D (ω,a.val))) (Icc s r)) ∧
      ∀ t i, IntervalIntegrable (fun a => D (ω,a) t i) volume 0 1 ∧
        ∫ a in (0:ℝ)..1, D (ω,a) t i = Y (ω,1) t i-Y (ω,0) t i := by
  obtain ⟨D,hD,hDmatch⟩ := exists_measurable_shortRangeLabelDerivative hY
  refine ⟨D,hD,?_⟩
  filter_upwards [hSafe,hDif] with ω hw hDF
  obtain ⟨hOpen,hFull,hLip,hGood⟩ := hw
  let q := projIcc (0:ℝ) 1 zero_le_one
  let g (a : ℝ) := Y (ω,q a)
  have hLocal (a : I) (ha : a ∈ S ω) (hi : a.val ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (D (ω,a.val)) a.val ∧ D (ω,a.val) ⟨0,left_mem_Icc.2 hT⟩ = x ω-y ω ∧
      ∀ s r : ℝ, 0 < s → r ≤ T →
        ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
          (extendDysonWindowPath hT (Y (ω,a)) t) (extendDysonWindowPath hT (Y (ω,a)) t)) (ξ (ω,a))
            (extendDysonWindowPath hT (D (ω,a.val))) (Icc s r) := by
    obtain ⟨hI,hm,hc,hW⟩ := hDF a hi
    obtain ⟨d,hd,h₀,hOde⟩ := exists_shortRangeMaskedInterpolation_derivative_of_open_primitive
      hT J hJ hN hLip.continuous hOpen (hW₀ ω) (fun a ha => (hGood a ha).1)
      (fun a ha => (hGood a ha).2) ha hi hI hm hc hW
    rw [hDmatch ω a.val d hd]
    exact ⟨hd,h₀,hOde⟩
  have hGoodAE : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), q a ∈ S ω :=
    ae_projIcc_mem_of_ae_unitInterval hOpen.measurableSet hFull
  have hDerivAE : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), HasDerivAt g (D (ω,a)) a := by
    filter_upwards [hGoodAE,ae_restrict_mem measurableSet_Ioo] with a ha hi
    have hqa : (q a).val = a := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hi))
    have h := (hLocal (q a) ha (hqa.symm ▸ hi)).1
    rwa [hqa] at h
  have hAE := hDerivAE.mono fun _ h => h.differentiableAt
  refine ⟨hLocal,?_⟩
  intro t i
  have hED : (fun a : ℝ => deriv g a t i) =ᵐ[volume.restrict (uIoc (0:ℝ) 1)]
      (fun a => D (ω,a) t i) := by
    rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1),← restrict_Ioo_eq_restrict_Ioc]
    exact hDerivAE.mono fun a ha => congrArg (fun d : DysonWindowPath n T => d t i) ha.deriv
  have hFTC := integral_shortRangeLabelDerivative_eq hLip hAE t i
  refine ⟨hFTC.1.congr_ae hED,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hED]
  exact hFTC.2

end LevyProbe
