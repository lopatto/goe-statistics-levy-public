module

public import Limiting.SmoothWeightedUpsilon
public import Limiting.AngularUpsilonValueContinuity

/-! Construction of the manuscript's angular operator on the positive weighted completion. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem norm_negI_mul (z : ℂ) : ‖-Complex.I * z‖ = ‖z‖ := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]

private theorem negI_mul_re_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (-Complex.I * z).re := by
  simpa [neg_mul, Complex.I_mul_re] using hz

private theorem same_angularWeightedGraph_value {r : ℝ} (hr₁ : r < 1) {R S : AngularProfilePair}
    (hR : R ∈ angularWeightedGraphSpace hr₁) (hS : S ∈ angularWeightedGraphSpace hr₁)
    (h : ∀ x : AngularSegment, R.1 x = S.1 x) : R = S := by
  apply AngularProfileCompatible.ext_value ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hR).1
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hS).1
  ext x
  exact h x

/-- `functionalnearfg` (local manuscript, Lemma 7.4): the weighted transform satisfies a
bounded-spectral-parameter form of the Lipschitz estimate from Bordenave–Guionnet,
Lemma 4.3. For `z` in the closed upper half-plane with `‖z‖ ≤ R`, the Lipschitz constant
may depend on `R`. The bound is asymmetric in the profile norms and implies the symmetric
form of the estimate. -/
theorem exists_exactClosedWeightedAngularUpsilon {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) :
    ∃ U : ℂ → AngularProfilePair → AngularProfilePair,
      (∀ z : ℂ, 0 ≤ z.im → ∀ F ∈ angularWeightedGraphSpace hr₁,
        (∀ a : AngularSegment, 0 < (F.1 a).re) →
        U z F ∈ angularWeightedGraphSpace hr₁ ∧ ∀ a : AngularSegment,
          angularProfileValueEval a (U z F) = angularUpsilonTransform β z
            (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)) ∧
      ∀ M d : ℝ, 0 < M → 0 < d → ∃ L ≥ 0,
        ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ M → ∀ F G : AngularProfilePair,
          F ∈ angularWeightedGraphSpace hr₁ → G ∈ angularWeightedGraphSpace hr₁ →
          (∀ a : AngularSegment, d ≤ (F.1 a).re) →
          (∀ a : AngularSegment, d ≤ (G.1 a).re) →
          ‖U z F-U z G‖ ≤ L*(‖F-G‖ + ‖(F-G).1‖*‖G‖) := by
  classical
  let Good (z : ℂ) (F : AngularProfilePair) : Prop :=
    0 ≤ z.im ∧ F ∈ angularC1Pairs hr ∧ ∀ a : AngularSegment, 0 < (F.1 a).re
  let Represents (z : ℂ) (F G : AngularProfilePair) : Prop :=
    G ∈ angularWeightedGraphSpace hr₁ ∧ ∀ x : AngularSegment, G.1 x =
      angularUpsilonTransform β z (angularProfileHomogeneousExtension β F) (normalizedAngularDirection x)
  have hExists (z : ℂ) (F : AngularProfilePair) (hF : Good z F) : ∃ S, Represents z F S := by
    obtain ⟨hz, hSm, hPos⟩ := hF
    obtain ⟨a, ha, hFloor⟩ := exists_segment_realFloor F hPos
    obtain ⟨H, d, hH, hd, hDer, rfl⟩ := hSm
    have hh := negI_mul_re_nonneg hz
    refine ⟨smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hDer,
      smoothWeightedUpsilonProfile_mem_graph hβ hβ₁ hr hr₁ ha hh hH hd hDer, ?_⟩
    exact smoothWeightedUpsilonProfile_value_eq hβ hβ₁ hr ha hz hH hd hDer
      (fun x hx => hFloor ⟨x, hx⟩)
  let S (z : ℂ) (F : AngularProfilePair) : AngularProfilePair :=
    if h : Good z F then Classical.choose (hExists z F h) else 0
  have hRep (z : ℂ) (F : AngularProfilePair) (hF : Good z F) : Represents z F (S z F) := by
    dsimp only [S]
    rw [dite_eq_left hF]
    exact Classical.choose_spec (hExists z F hF)
  have hMixed : ∀ M a : ℝ, 0 < M → 0 < a → ∃ L ≥ 0,
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ M → ∀ F G : AngularProfilePair,
        F ∈ angularC1Pairs hr → G ∈ angularC1Pairs hr →
        (∀ x : AngularSegment, a ≤ (F.1 x).re) →
        (∀ x : AngularSegment, a ≤ (G.1 x).re) →
        ‖S z F-S z G‖ ≤ L*(‖F-G‖ + ‖(F-G).1‖*‖G‖) := by
    intro M a hM ha
    obtain ⟨L,hL₀,hL₁⟩ := exists_norm_smoothWeightedUpsilonProfile_sub_le_mixed
      hβ hβ₁ hr hr₁ ha hM.le
    refine ⟨L,hL₀,?_⟩
    intro z hz hNz F G hSF hSG hF hG
    have hsF := hRep z F ⟨hz,hSF,fun x => ha.trans_le (hF x)⟩
    have hsG := hRep z G ⟨hz,hSG,fun x => ha.trans_le (hG x)⟩
    obtain ⟨H, d, hH, hd, hHd, rfl⟩ := hSF
    obtain ⟨J, e, hJ, he, hJe, rfl⟩ := hSG
    have hh := negI_mul_re_nonneg hz
    let P := smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hH hd hHd
    let Q := smoothWeightedUpsilonProfile hβ hβ₁ hr ha hh hJ he hJe
    have hP (x : AngularSegment) := smoothWeightedUpsilonProfile_value_eq hβ hβ₁ hr ha hz hH hd hHd
      (fun v hv => hF ⟨v, hv⟩) x
    have hQ (x : AngularSegment) := smoothWeightedUpsilonProfile_value_eq hβ hβ₁ hr ha hz hJ he hJe
      (fun v hv => hG ⟨v, hv⟩) x
    have hP' : S z (angularC1Pair hr hH hd) = P := same_angularWeightedGraph_value hr₁ hsF.1
      (smoothWeightedUpsilonProfile_mem_graph hβ hβ₁ hr hr₁ ha hh hH hd hHd)
      (fun x => (hsF.2 x).trans (hP x).symm)
    have hQ' : S z (angularC1Pair hr hJ he) = Q := same_angularWeightedGraph_value hr₁ hsG.1
      (smoothWeightedUpsilonProfile_mem_graph hβ hβ₁ hr hr₁ ha hh hJ he hJe)
      (fun x => (hsG.2 x).trans (hQ x).symm)
    rw [hP', hQ']
    exact hL₁ hh (by rwa [norm_negI_mul])
      hH hd hHd hJ he hJe (fun x hx => hF ⟨x,hx⟩) (fun x hx => hG ⟨x,hx⟩)
  let D : Set ℂ := {z | 0 ≤ z.im}
  have hL : SmoothPositiveAngularLipschitzOn hr D S := by
    intro M a K hM ha hK
    obtain ⟨L,hL₀,hLip⟩ := hMixed M a hM ha
    refine ⟨L*(1+K),by positivity,?_⟩
    intro z hz hzM F G hF hG _ hGK hFP hGP
    have hV : ‖(F-G).1‖ ≤ ‖F-G‖ := le_max_left ..
    have hProd := mul_le_mul hV hGK (norm_nonneg _) (norm_nonneg _)
    exact (hLip z hz hzM F G hF hG hFP hGP).trans <|
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hProd) hL₀).trans_eq (by ring)
  let U := completeSmoothAngularOperator hr hr₁ S
  refine ⟨U,?_,?_⟩
  · intro z hz F hF hFP
    exact completeSmoothAngularOperator_represents hr hr₁ hL
      (fun z hz F hF hR => hRep z F ⟨hz,hF,hR⟩)
      (fun z hz a => continuousOn_angularUpsilonValue hβ hβ₁ hr hr₁ hz a)
      z hz F hF hFP
  · intro M a hM ha
    obtain ⟨L,hL₀,hLip⟩ := hMixed M (a/2) hM (half_pos ha)
    refine ⟨L,hL₀,?_⟩
    intro z hz hNz F G hF hG hFP hGP
    let u := smoothAngularSeq hr hr₁ hF
    let v := smoothAngularSeq hr hr₁ hG
    have hu := smoothAngularSeq_tendsto hr hr₁ hF
    have hv := smoothAngularSeq_tendsto hr hr₁ hG
    have hUF := tendsto_completeSmoothAngularOperator hr hr₁ hL (show z ∈ D from hz) hF
      (fun x => ha.trans_le (hFP x))
    have hUG := tendsto_completeSmoothAngularOperator hr hr₁ hL (show z ∈ D from hz) hG
      (fun x => ha.trans_le (hGP x))
    have hLeft : Tendsto (fun n => ‖S z (u n)-S z (v n)‖) atTop (𝓝 ‖U z F-U z G‖) :=
      (hUF.sub hUG).norm
    have hValLim : Tendsto (fun n => (u n-v n).1) atTop (𝓝 ((F-G).1)) :=
      (continuous_fst.continuousAt (x := F-G)).tendsto.comp (hu.sub hv)
    have hRight : Tendsto (fun n => L*(‖u n-v n‖ + ‖(u n-v n).1‖*‖v n‖))
        atTop (𝓝 (L*(‖F-G‖ + ‖(F-G).1‖*‖G‖))) :=
      ((hu.sub hv).norm.add (hValLim.norm.mul hv.norm)).const_mul L
    apply le_of_tendsto_of_tendsto hLeft hRight
    filter_upwards [eventually_smoothAngularSeq_bounds hr hr₁ hF ha le_rfl hFP,
      eventually_smoothAngularSeq_bounds hr hr₁ hG ha le_rfl hGP] with n hBu hBv
    exact hLip z hz hNz (u n) (v n) (smoothAngularSeq_mem hr hr₁ hF n)
      (smoothAngularSeq_mem hr hr₁ hG n) hBu.2 hBv.2

/-- The original weighted operator is defined throughout the closed upper
half-plane and is uniformly Lipschitz on bounded positive profile sets. -/
theorem exists_exactWeightedAngularUpsilon_closed {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) :
    ∃ U : ℂ → AngularProfilePair → AngularProfilePair,
      IsWeightedAngularUpsilonOn β hr₁ {z : ℂ | 0 ≤ z.im} U ∧
      ∀ ε : ℝ, UniformPositiveAngularLipschitzOn hr₁ {z : ℂ | 0 ≤ z.im} ε U := by
  obtain ⟨U, hRep, hMixed⟩ := exists_exactClosedWeightedAngularUpsilon hβ hβ₁ hr hr₁
  refine ⟨U, hRep, ?_⟩
  intro ε d K hd hK
  let M := max 1 ε⁻¹
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨L, hL₀, hLip⟩ := hMixed M d hM hd
  refine ⟨L * (1 + K), by positivity, ?_⟩
  intro z hz hzM F G hF hG _ hGK hFP hGP
  have hValue : ‖(F-G).1‖ ≤ ‖F-G‖ := le_max_left ..
  have hProduct := mul_le_mul hValue hGK (norm_nonneg _) (norm_nonneg _)
  exact (hLip z hz (hzM.trans (le_max_right ..)) F G hF hG hFP hGP).trans <|
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hProduct) hL₀).trans_eq (by ring)

/-- The weighted transform with its uniform Lipschitz bound, in the form used by
the local-law proofs. -/
theorem exists_exactWeightedAngularUpsilon {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) :
    ∃ U : ℂ → AngularProfilePair → AngularProfilePair, IsWeightedAngularUpsilon β hr₁ U ∧
      ∀ ε : ℝ, UniformPositiveAngularLipschitz hr₁ ε U := by
  obtain ⟨U,hRep,hLip⟩ := exists_exactWeightedAngularUpsilon_closed hβ hβ₁ hr hr₁
  refine ⟨U,?_,?_⟩
  · intro z hz
    have hz' : 0 ≤ z.im := (show 0 < z.im from hz).le
    exact hRep z hz'
  · intro ε d K hd hK
    obtain ⟨L,hL,h⟩ := hLip ε d K hd hK
    refine ⟨L,hL,fun z hz => ?_⟩
    have hz' : 0 ≤ z.im := (show 0 < z.im from hz).le
    exact h z hz'

end LevyProbe
