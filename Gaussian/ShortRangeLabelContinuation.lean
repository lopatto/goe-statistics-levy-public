module

public import Gaussian.ShortRangeMaskedLipschitz
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A full-measure set of ordered shortened labels determines one Lipschitz path family. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped unitInterval NNReal

namespace LevyProbe

/-- Every nonempty relatively open part of the closed unit label interval has positive
Lebesgue measure, including neighborhoods of the two endpoint labels. -/
theorem isOpenPosMeasure_unitInterval : IsOpenPosMeasure (volume : Measure I) := by
  constructor
  intro U hU hne
  rcases isOpen_induced_iff.1 hU with ⟨V,hV,rfl⟩
  rcases hne with ⟨α,hα⟩
  have hαcl : (α:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact α.property
  have hInside : (V ∩ Ioo (0:ℝ) 1).Nonempty := mem_closure_iff.1 hαcl V hV hα
  rw [unitInterval.volume_apply]
  apply ne_of_gt
  refine ((hV.inter isOpen_Ioo).measure_pos volume hInside).trans_le (measure_mono ?_)
  intro x hx
  exact ⟨⟨x,Ioo_subset_Icc_self hx.2⟩,hx.1,rfl⟩

/-- The shortened solutions on a full-measure set of labels extend uniquely by uniform
continuity to one Lipschitz family in the compact time-path norm. Its constant does not
depend on the smallest gaps of the individual solutions. -/
theorem exists_lipschitz_shortRangeMaskedInterpolation_of_ae
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin n → Finset (Fin n))
    (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) {N : ℝ} (hN : 0 ≤ N)
    {L : ℝ≥0} {x₀ y₀ : Fin n → ℝ} {B : DysonWindowPath n T}
    {Z F : I → DysonWindowPath n T} {S : Set I} (hF : LipschitzWith L F)
    (hS : ∀ᵐ a : I, a ∈ S)
    (hSol : ∀ a ∈ S, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial a.val x₀ y₀) (B+dysonWindowSignalPrimitive hT (F a)) (Z a))
    (hSep : ∀ a ∈ S, ∀ t, StrictMono (Z a t)) :
    ∃ G : I → DysonWindowPath n T,
      LipschitzWith ⟨‖x₀-y₀‖+T*L,by positivity⟩ G ∧ EqOn G Z S := by
  let _ : IsOpenPosMeasure (volume : Measure I) := isOpenPosMeasure_unitInterval
  have hd : Dense S := volume.dense_of_ae hS
  have hLip := lipschitzOnWith_shortRangeMaskedInterpolation hT J hJ hN
    (LipschitzWith.subtype_val (Icc (0:ℝ) 1)) hF hSol hSep
  let f (a : S) := Z a.val
  have hf : LipschitzWith ⟨‖x₀-y₀‖+T*L,by positivity⟩ f :=
    lipschitzOnWith_iff_restrict.1 hLip
  exact ⟨hd.extend f, hd.lipschitzWith_extend hf, fun a ha => hd.extend_eq hf.continuous ⟨a,ha⟩⟩

end LevyProbe
