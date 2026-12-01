module

public import Gaussian.ShortRangeNativeOmissionComparison
public import Gaussian.ShortRangeShortenedRigidityTransfer
public import Gaussian.ShortRangeIndexMaskBridges

/-! The native sharp force gives the physical shortened rigidity on the same event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The actual original and shortened equations and the sharp omitted row
bound imply both the full centered path comparison and the shortened
rigidity around the observed relative classical frame. -/
theorem ae_shortRange_nativeOriginalComparison
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {n left right k : ℕ}
    {T : ℝ≥0} (hT : 0 < T)
    (start : Ω → Fin n → ℝ) (C Z X F Γ : Ω → DysonWindowPath n T)
    (rate : Ω → Fin n → C(Icc (0:ℝ) (T:ℝ),ℝ)) (origin : Fin n)
    (ext band : Finset (Fin n)) (good : Set Ω)
    {omission rig error : ℝ} (hOmission : 0 ≤ omission) (hSize : (T:ℝ)*omission+rig ≤ error) :
    let hT₀ := NNReal.coe_nonneg T
    let N := (n:ℝ)
    let J := shortRangeIndexNeighbors (n:=n) left right k
    let m (w : Ω) := rate w origin
    (∀ᵐ w ∂Q, ((start w,C w),Z w) ∈ dysonWindowSolutionGraph n hT₀ ∧
      F w = shortRangeExteriorForcePath J ext N (Z w) (m w)) →
    (∀ᵐ w ∂Q, AdditiveDriftWindowSolves hT₀ (shortRangeMaskedDysonRepulsion J N)
      (start w) (C w+dysonWindowSignalPrimitive hT₀ (F w)) (X w) ∧ ∀ t, StrictMono (X w t)) →
    (∀ᵐ w ∂Q, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ), 0 < t.val → ∀ i : Fin n, i ∉ ext →
      |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z w t i-Z w t j)⁻¹+m w t| ≤ omission) →
    (∀ᵐ w ∂Q, w ∈ good →
      Γ w ⟨0,le_rfl,hT₀⟩ origin = 0 ∧
      (∀ t : Icc (0:ℝ) (T:ℝ),
        HasDerivWithinAt (fun s => Γ w (projIcc (0:ℝ) T hT₀ s) origin)
          (-(m w t)) (Icc (0:ℝ) (T:ℝ)) t.val) ∧
      ∀ (t : Icc (0:ℝ) (T:ℝ)) i, i ∈ band → |Z w t i-Γ w t i| ≤ rig) →
    (∀ᵐ w ∂Q, w ∈ good →
      ‖X w-dysonWindowCenteredByRate hT₀ (Z w) (m w)‖ ≤ (T:ℝ)*omission) ∧
    (∀ᵐ w ∂Q, w ∈ good → ∀ (t : Icc (0:ℝ) (T:ℝ)) i, i ∈ band →
      |X w t i-(Γ w t i-Γ w t origin)| ≤ error) := by
  intro hT₀ N J m hFull hShort hBound hRig
  have hSym : ∀ i j, j ∈ J i ↔ i ∈ J j := shortRangeIndexNeighbors_symmetric left right k
  have hZ := hFull.mono fun _ hw => hw.1
  have hX : ∀ᵐ w ∂Q, AdditiveDriftWindowSolves hT₀ (shortRangeMaskedDysonRepulsion J N)
      (start w) (C w+dysonWindowSignalPrimitive hT₀ (shortRangeExteriorForcePath J ext N (Z w) (m w))) (X w) ∧
      ∀ t, StrictMono (X w t) := by
    filter_upwards [hFull,hShort] with w hw hx
    rw [← hw.2]
    exact hx
  have h := ae_shortRange_native_omission_comparison hT J hSym ext start C Z X m good hOmission hZ hX hBound
  refine ⟨h,ae_shortRange_shortened_rigidity_of_full X Z Γ m origin good band hSize h ?_⟩
  filter_upwards [hRig] with w hw hGood
  obtain ⟨hZero,hDeriv,hError⟩ := hw hGood
  refine ⟨?_,?_,hError⟩
  · change Γ w (projIcc (0:ℝ) T hT₀ 0) origin = 0
    rwa [projIcc_of_mem _ (show (0:ℝ) ∈ Icc (0:ℝ) (T:ℝ) from ⟨le_rfl,hT₀⟩)]
  · intro t ht
    exact (hDeriv ⟨t,Ioo_subset_Icc_self ht⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end LevyProbe
