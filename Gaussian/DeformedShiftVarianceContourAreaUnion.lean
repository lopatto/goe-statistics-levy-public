module

public import Gaussian.DeformedShiftVarianceContourQuadrants
public import Gaussian.DeformedShiftVarianceContourAreaLinear

/-! The stochastic area convention agrees with the four exact signed
rectangles in the deterministic variance. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

theorem continuousOn_uncurry_deformedShiftVarianceContourActual
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t) :
    let S := {z : ℂ | z.im ≠ 0}
    ContinuousOn (uncurry (deformedShiftVarianceContourActual u t)) (S ×ˢ S) := by
  intro S
  have h := differentiableOn_deformedShiftVarianceContourKernels hn u ht
  have hSign : ContinuousOn (uncurry (deformedShiftVarianceContourSigned u t)) (S ×ˢ S) :=
    h.2.2.continuousOn
  have hQ : ContinuousOn (uncurry (deformedShiftVarianceContourCorrection u t)) (S ×ˢ S) :=
    h.2.1.continuousOn
  apply (hSign.add (hQ.const_mul (2:ℂ))).congr
  intro p _
  change deformedShiftVarianceContourActual u t p.1 p.2 =
    deformedShiftVarianceContourSigned u t p.1 p.2+2*deformedShiftVarianceContourCorrection u t p.1 p.2
  unfold deformedShiftVarianceContourActual deformedShiftVarianceContourSigned
  ring

theorem disjoint_deformedShiftVarianceContourStrip {a b ε H : ℝ} (hε : 0 < ε) :
    Disjoint (deformedShiftVarianceContourStrip a b ε H true)
      (deformedShiftVarianceContourStrip a b ε H false) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  have hp' : ε ≤ p.2 := hp.2.1
  have hq' : p.2 ≤ -ε := hq.2.2
  linarith only [hε,hp',hq']

theorem deformedShiftVarianceContourAreaPair_union_eq_sum
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {a b ε H : ℝ} (hε : 0 < ε) {K : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; ContinuousOn (uncurry K) (S ×ˢ S)) :
    let D := deformedShiftVarianceContourStrip a b ε H
    let U := D true ∪ D false
    deformedShiftVarianceContourAreaPair f g χ U U K =
      ∑ s : Bool, ∑ q : Bool, deformedShiftVarianceContourAreaPair f g χ (D s) (D q) K := by
  intro D U
  let S := {z : ℂ | z.im ≠ 0}
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let Z (p : (ℝ × ℝ) × (ℝ × ℝ)) := (z p.1,z p.2)
  let A := uncurry (helfferDbarTwice f χ)
  let B := uncurry (helfferDbarTwice g χ)
  let F (V : Set (ℝ × ℝ)) (p : ℝ × ℝ) := A p*(∫ q in V, B q*K (z p) (z q))
  have hz : Continuous z := by unfold z; fun_prop
  have hZ : Continuous Z := (hz.comp continuous_fst).prodMk (hz.comp continuous_snd)
  have hD (s : Bool) : IsCompact (D s) := isCompact_deformedShiftVarianceContourStrip _ _ _ _ _
  have hU : IsCompact U := (hD true).union (hD false)
  have hN {s : Bool} {p : ℝ × ℝ} (hp : p ∈ D s) : z p ∈ S := by
    change (z p).im ≠ 0
    have hZ' : (z p).im = p.2 := by simp [z,Complex.mul_im]
    rw [hZ']
    cases s
    · exact ((show p.2 ≤ -ε from hp.2.2).trans_lt (neg_neg_of_pos hε)).ne
    · exact (hε.trans_le (show ε ≤ p.2 from hp.2.1)).ne'
  have hN' {p : ℝ × ℝ} (hp : p ∈ U) : z p ∈ S := hp.elim hN hN
  have hMap : MapsTo Z (U ×ˢ U) (S ×ˢ S) := fun _ hp => ⟨hN' hp.1,hN' hp.2⟩
  have hKC : ContinuousOn (uncurry K ∘ Z) (U ×ˢ U) :=
    hK.comp hZ.continuousOn hMap
  have hI : IntegrableOn (F U) U := integrableOn_deformedShiftVarianceContourAreaPair_integrand
    hf hg hχ hU hU hKC
  have hB : Continuous B := continuous_uncurry_helfferDbarTwice hg hχ
  have hPair (s : Bool) : (∫ p in D s, F U p) =
      (∫ p in D s, F (D true) p)+(∫ p in D s, F (D false) p) := by
    have hSub (q : Bool) : D q ⊆ U := by
      cases q
      · exact subset_union_right
      · exact subset_union_left
    have hF (q : Bool) : IntegrableOn (F (D q)) (D s) :=
      integrableOn_deformedShiftVarianceContourAreaPair_integrand hf hg hχ (hD s) (hD q)
        (hKC.mono (fun p hp => ⟨hSub s hp.1,hSub q hp.2⟩))
    rw [← integral_add (hF true) (hF false)]
    apply setIntegral_congr_fun (hD s).measurableSet
    intro p hp
    have hF₀ (q : Bool) : IntegrableOn (fun p' => B p'*K (z p) (z p')) (D q) := by
      have hK₀ : ContinuousOn (fun w => K (z p) (z w)) (D q) :=
        hKC.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hw => ⟨hSub s hp,hSub q hw⟩)
      exact (hB.continuousOn.mul hK₀).integrableOn_compact (hD q)
    change A p*(∫ q in U, B q*K (z p) (z q)) = _
    unfold U
    rw [setIntegral_union (disjoint_deformedShiftVarianceContourStrip hε) (hD false).measurableSet
      (hF₀ true) (hF₀ false),mul_add]
  simp_rw [deformedShiftVarianceContourAreaPair_eq_nested]
  change (∫ p in U, F U p) = ∑ s : Bool, ∑ q : Bool, ∫ p in D s, F (D q) p
  rw [show U = D true ∪ D false by rfl,
    setIntegral_union (disjoint_deformedShiftVarianceContourStrip hε) (hD false).measurableSet
      (hI.mono_set subset_union_left) (hI.mono_set subset_union_right),
    hPair true,hPair false]
  simp only [Fintype.sum_bool]

theorem deformedShiftVarianceContourVariance_eq_area_union
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b ε H : ℝ} (hε : 0 < ε) :
    let D := deformedShiftVarianceContourStrip a b ε H
    let U := D true ∪ D false
    deformedShiftVarianceContourVariance u t f χ a b ε H =
      (1/(2*Real.pi^2))*
        (deformedShiftVarianceContourAreaPair f f χ U U (deformedShiftVarianceContourActual u t)).re := by
  intro D U
  unfold deformedShiftVarianceContourVariance
  rw [deformedShiftVarianceContourAreaPair_union_eq_sum hf hf hχ hε
    (continuousOn_uncurry_deformedShiftVarianceContourActual hn u ht)]

end LevyProbe
