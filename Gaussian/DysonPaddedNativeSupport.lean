module

public import Gaussian.DysonPaddedPairWindow
public import Gaussian.DysonCoarsePathSupport

/-! Coarse native position control on the actual two-center carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- For each native endpoint of the enlarged coupling, the selected path
stays within the original polynomial support bound on the whole unit
window, apart from the initial position event and an overwhelming
Brownian tail. -/
theorem eventually_measureReal_native_position_bad_le (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure Q]
      {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
      (R : DysonPaddedPairWindow P Q 1 center outer gap d) (b : Bool) (rough : ℝ),
      let A := P.prod Q
      A.real {p | ∃ t, rough < ‖R.nativePath b p t‖} ≤
        A.real {p | rough-8*(((n+1:ℕ):ℝ))^3 < ‖d b p.1‖}+(((n+1:ℕ):ℝ))^(-D) := by
  have hCoarse := (tendsto_add_atTop_nat 1).eventually
    (eventually_measureReal_dyson_unitInterval_displacement_bad_le D)
  filter_upwards [eventually_ge_atTop (1:ℕ),hCoarse] with n hn hCoarseN
  intro Ω _ P _ Q _ center outer gap d R b rough A
  let E := DysonPaddedBrownianSamples n
  let dim := n+1
  let N := ((n+1:ℕ):ℝ)
  let σ := Real.sqrt (2/N)
  let r := dysonPaddedRank (center b)
  let hT : 0 ≤ (1:ℝ) := zero_le_one
  let f₂ : MeasurePreserving (Prod.snd : Ω × E → E) A Q := measurePreserving_snd
  let W (i : Fin dim) (t : ℝ≥0) (p : Ω × E) := R.nativeBrownian (r i) t p.2
  let x (_ : Unit) (p : Ω × E) := extendDysonWindowPath hT (R.nativePath b p)
  let C (p : Ω × E) := dysonPaddedWindowObserve r (R.signal p.2)
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ n+1)
  have hσ : σ ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by
    rw [one_pow]
    exact (div_le_one ((by norm_num : (0:ℝ)<2).trans_le hN)).2 hN⟩)
  have hW (i : Fin dim) : IsBrownianReal (W i) A :=
    isBrownianReal_comp_measurePreserving f₂ (R.nativeBrownian_law (r i))
  have hX : ∀ᵐ p ∂A, ∀ a : Unit, DysonPathOn 1 (fun t i => σ*W i t.toNNReal p) (x a p) := by
    filter_upwards [(R.native_selection b).graph,f₂.quasiMeasurePreserving.ae R.native_signal] with p hp hSig
    intro a
    have hG : DysonPathOn 1 (extendDysonWindowPath hT (C p)) (x a p) := hp.2
    refine ⟨hG.continuousOn,hG.strictMono,?_⟩
    intro t ht i
    have h := hG.integral_eq t ht i
    rw [extendDysonWindowPath_of_mem hT (C p) ht] at h
    exact h.trans (congrArg (fun z : ℝ => x a p 0 i+z+
      ∫ v in (0:ℝ)..t, dysonRepulsion (x a p v) i) (hSig ⟨t,ht⟩ (r i)))
  have hDis := hCoarseN hW (x:=x) (R:=1) (σ:=σ) le_rfl (Real.sqrt_nonneg _) hσ hX
  let badStart : Set (Ω × E) := {p | rough-8*N^3 < ‖d b p.1‖}
  let badMove : Set (Ω × E) := {p | ∃ a : Unit, ∃ t ∈ Icc (0:ℝ) 1, ∃ i : Fin dim,
    8*N^3 < |x a p t i-x a p 0 i|}
  let bad : Set (Ω × E) := {p | ∃ t, rough < ‖R.nativePath b p t‖}
  have hInc : bad ≤ᵐ[A] badStart ∪ badMove := by
    filter_upwards [(R.native_selection b).graph] with p hp
    rintro ⟨t,ht⟩
    by_contra hBad
    have hStart : ‖d b p.1‖ ≤ rough-8*N^3 := le_of_not_gt fun h => hBad (Or.inl h)
    have hMove (i : Fin dim) : |x () p t.val i-x () p 0 i| ≤ 8*N^3 :=
      le_of_not_gt fun h => hBad (Or.inr ⟨(),t.val,t.property,i,h⟩)
    have hxt : x () p t.val = R.nativePath b p t :=
      extendDysonWindowPath_of_mem hT _ t.property
    have hx₀ : x () p 0 = d b p.1 := hp.1
    have hNorm : ‖R.nativePath b p t-d b p.1‖ ≤ 8*N^3 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      have h := hMove i
      rw [hxt,hx₀] at h
      exact h
    have hTriangle : ‖R.nativePath b p t‖ ≤ ‖R.nativePath b p t-d b p.1‖+‖d b p.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (R.nativePath b p t-d b p.1) (d b p.1)
    linarith only [hTriangle,hNorm,hStart,ht]
  exact (ENNReal.toReal_mono (measure_ne_top A _) (measure_mono_ae hInc)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hDis))

end DysonPaddedPairWindow
end LevyProbe
