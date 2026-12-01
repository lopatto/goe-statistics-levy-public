module

public import Gaussian.ShortRangeLabelFTC
public import Gaussian.ShortRangeCappedWindowSurvivors

/-! A common shortened path family and its exact parameter derivative on the surviving labels. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval NNReal Interval

namespace LevyProbe

/-- The ordered shortened equations on an open full-measure set of labels determine
a Lipschitz continuation. Its exact reciprocal-square forced derivative on the surviving
interior labels integrates to the difference between its endpoint paths. -/
theorem exists_shortRangeMaskedLabelFTC {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    {N : ℝ} (hN : 0 ≤ N) {L : ℝ≥0} {x₀ y₀ : Fin n → ℝ} {B : DysonWindowPath n T}
    {Z F F' : I → DysonWindowPath n T} (hF : LipschitzWith L F) {S : Set I}
    (hS : IsOpen S) (hFull : ∀ᵐ a : I, a ∈ S)
    (hSol : ∀ a ∈ S, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial a.val x₀ y₀) (B+dysonWindowSignalPrimitive hT (F a)) (Z a))
    (hSep : ∀ a ∈ S, ∀ t, StrictMono (Z a t))
    (hF' : ∀ a ∈ S, a.val ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun β : ℝ => F (projIcc 0 1 zero_le_one β)) (F' a) a.val) :
    ∃ (G : I → DysonWindowPath n T) (D : ℝ → DysonWindowPath n T),
      LipschitzWith ⟨‖x₀-y₀‖+T*L,by positivity⟩ G ∧ EqOn G Z S ∧ Measurable D ∧
      (∀ a ∈ S, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun β : ℝ => G (projIcc 0 1 zero_le_one β)) (D a.val) a.val ∧
        D a.val ⟨0,left_mem_Icc.2 hT⟩ = x₀-y₀ ∧
        ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
          (extendDysonWindowPath hT (Z a) t) (extendDysonWindowPath hT (Z a) t))
          (extendDysonWindowPath hT (F' a)) (extendDysonWindowPath hT (D a.val)) (Icc 0 T)) ∧
      ∀ t i, IntervalIntegrable (fun a => D a t i) volume 0 1 ∧
        ∫ a in (0:ℝ)..1, D a t i = G 1 t i-G 0 t i := by
  obtain ⟨G,hG,hEq⟩ := exists_lipschitz_shortRangeMaskedInterpolation_of_ae hT J hJ hN
    hF hFull hSol hSep
  let q := projIcc (0:ℝ) 1 zero_le_one
  let g (a : ℝ) := G (q a)
  let D := deriv g
  have hm : Measurable D := measurable_deriv g
  have hgSol (a : I) (ha : a ∈ S) :
      AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
        (dysonInterpolateInitial a.val x₀ y₀) (B+dysonWindowSignalPrimitive hT (F a)) (G a) :=
    (hEq ha).symm ▸ hSol a ha
  have hgSep (a : I) (ha : a ∈ S) (t : Icc (0:ℝ) T) : StrictMono (G a t) :=
    (hEq ha).symm ▸ hSep a ha t
  have hLocal (a : I) (ha : a ∈ S) (hi : a.val ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (D a.val) a.val ∧
      D a.val ⟨0,left_mem_Icc.2 hT⟩ = x₀-y₀ ∧
      ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
        (extendDysonWindowPath hT (Z a) t) (extendDysonWindowPath hT (Z a) t))
        (extendDysonWindowPath hT (F' a)) (extendDysonWindowPath hT (D a.val)) (Icc 0 T) := by
    obtain ⟨d,hd,hd₀,hOde⟩ := exists_shortRangeMaskedInterpolation_derivative_of_open hT J hJ hN
      hG.continuous hS hgSol hgSep ha hi (hF' a ha hi)
    have hD : D a.val = d := hd.deriv
    rw [hD]
    refine ⟨hd,hd₀,?_⟩
    rwa [hEq ha] at hOde
  have hGood : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), q a ∈ S :=
    ae_projIcc_mem_of_ae_unitInterval hS.measurableSet hFull
  have hAE : ∀ᵐ a : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), DifferentiableAt ℝ g a := by
    filter_upwards [hGood,ae_restrict_mem measurableSet_Ioo] with a ha hi
    have hqa : (q a).val = a := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hi))
    have h := (hLocal (q a) ha (hqa.symm ▸ hi)).1.differentiableAt
    rwa [hqa] at h
  exact ⟨G,D,hG,hEq,hm,hLocal,fun t i => integral_shortRangeLabelDerivative_eq hG hAE t i⟩

end LevyProbe
