module

public import EntryLaw.SmallAlphaGaussianMoments
public import EntryLaw.StableCavityMomentMean
public import EntryLaw.SmallAlphaScalarMoments

/-! Assembly of the two native scalar moment estimates for the small-energy bootstrap. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

private theorem norm_integral_diff_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ‖(∫ x, f x ∂μ)-(∫ x, g x ∂μ)‖ ≤ ∫ x, ‖f x-g x‖ ∂μ := by
  rw [← integral_sub hf hg]
  exact norm_integral_le_integral_norm _

/-- Both equations `spzrpz` hold for the actual removal matrix at the source
height and under the source one-site moment assumptions. -/
theorem eventually_smallAlpha_scalarResidual {α s ε q : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1) (hq : 0 < q)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
      let I := ∫ x, (-Complex.I*diagonalResolvent x j E η)^((q : ℝ) : ℂ) ∂Q
      let J := ∫ x, ‖diagonalResolvent x j E η‖^q ∂Q
      let e := K*(Real.log n)^K * (((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-removalComparisonExponent p)+
        1/((n : ℝ)^(s/2)*η^(α/2)))
      ‖I-angularProfileScalarMomentTransform (α/2) q z γ‖ ≤ e ∧
      ‖(J : ℂ)-angularProfileAbsoluteMomentTransform (α/2) q z γ‖ ≤ e := by
  obtain ⟨C,hC,hComp⟩ := eventually_smallAlpha_scalar_cavity_moments hα hs hε hq p law
  obtain ⟨D,hD,hG⟩ := eventually_smallAlpha_gaussianMoments_near_gamma hα hs hε.1 hq p law
  let K := max (max C D) s
  have hCK : C ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hDK : D ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hSK : s ≤ K := le_max_right _ _
  have hK : 0 < K := hC.trans_le hCK
  refine ⟨K,hK,?_⟩
  filter_upwards [hComp,hG,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hComp hG hLog
  intro j E η hη hZ hHeight Q hLo hUp γ z I J e
  let Ω := UpperIndex n → ℝ × ℝ
  let P := coupledUpperPairs law n
  let f : Ω → UpperEntries n := removedFromPairs p
  let L (x : UpperEntries n) := -Complex.I*diagonalResolvent x j E η
  let Y (x : UpperEntries n) := diagonalResolvent x j E η
  let W := singleCavityDenominators p j E η
  let S (x : Ω) := cavityDenominator E η (diagonalCavitySum (f x) j E η)
  let B (x : Ω) := cavityDenominator E η (stableDiagonalCavitySum p x j E η)
  let T (x : Ω) := (W x).2.2
  let M (F : Ω → ℂ) (x : Ω) := (F x)^(-(q : ℂ))
  let A (F : Ω → ℂ) (x : Ω) := ((‖(F x)⁻¹‖^q : ℝ) : ℂ)
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hηZ : η ≤ ‖z‖ := by simpa [z,Complex.mul_im] using Complex.im_le_norm z
  have hHt : η ≤ ε⁻¹ := hηZ.trans hZ
  have hMap : P.map f = Q := map_coupledUpperPairs_removed p law n
  have hFM : Measurable f := measurable_removedFromPairs p n
  have hW : Measurable W := measurable_singleCavityDenominators p j E η hη.ne'
  have hS (x : Ω) : S x = (W x).1 := by
    simp only [S,W,f,singleCavityDenominators,activeRemovedCavitySum_empty_eq _ _ _ _ _ hη.ne']
  have hB (x : Ω) : B x = (W x).2.1 := by
    simp only [B,W,singleCavityDenominators,activeStableCavitySum_empty_eq _ _ _ _ _ hη.ne']
  have hTl (x : Ω) : (T x)⁻¹ = L (f x) := by
    simp only [T,W,L,f,singleCavityDenominators,activeRemovedCavitySum_empty_eq _ _ _ _ _ hη.ne',
      activePivotError_empty_eq _ _ _ _ hη.ne',negI_mul_diagonalResolvent_eq_cavityDenominator_inv _ _ _ _ hη.ne']
  have hRe (x : Ω) := singleCavityDenominators_re_ge p j E η hη x
  have hMI (F : Ω → ℂ) (hF : Measurable F) (hRe' : ∀ x, η ≤ (F x).re) : Integrable (M F) P :=
    integrable_cpow_neg_of_re_ge P hF hq.le hη hRe'
  have hMI₀ := hMI T hW.snd.snd (fun x => (hRe x).2.2)
  have hMI₁ := hMI S (by rw [funext hS]; exact hW.fst) (fun x => hS x ▸ (hRe x).1)
  have hMI₂ := hMI B (by rw [funext hB]; exact hW.snd.fst) (fun x => hB x ▸ (hRe x).2.1)
  have hA (F : Ω → ℂ) (x : Ω) : A F x = (‖M F x‖ : ℂ) := by
    unfold A M
    rw [← Complex.ofReal_neg,Complex.norm_cpow_real,norm_inv,← Real.rpow_neg_eq_inv_rpow]
  have hAI (F : Ω → ℂ) (hM : Integrable (M F) P) : Integrable (A F) P :=
    hM.norm.ofReal.congr (ae_of_all _ fun x => (hA F x).symm)
  have hM₀ (x : Ω) : M T x = (L (f x))^(q : ℂ) := by
    unfold M
    have hReT : 0 < (T x).re := hη.trans_le (hRe x).2.2
    rw [← inv_cpow_of_re_pos hReT q,hTl]
  have hA₀ (x : Ω) : A T x = ((‖Y (f x)‖^q : ℝ) : ℂ) := by
    unfold A
    rw [hTl]
    simp only [L,Y,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have hLc : Continuous L := (continuous_resolventEntry j j E η hη.ne').const_mul _
  have hLp : Continuous (fun x => (L x)^(q : ℂ)) := by
    apply continuous_iff_continuousAt.2
    intro x
    have hP : 0 < (L x).re := by
      simpa only [L,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using diagonalResolvent_im_pos x j E η hη
    have hPlane : L x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hP)
    exact (Complex.hasStrictDerivAt_cpow_const hPlane).hasDerivAt.continuousAt.comp hLc.continuousAt
  have hYp : Measurable (fun x => ‖Y x‖^q) := (measurable_rpow_const q).comp
    ((continuous_resolventEntry j j E η hη.ne').norm.measurable)
  have hI : I = ∫ x, M T x ∂P := by
    change (∫ y, (L y)^(q : ℂ) ∂Q) = _
    rw [← hMap,integral_map hFM.aemeasurable hLp.stronglyMeasurable.aestronglyMeasurable]
    simp_rw [hM₀]
    rfl
  have hJ : (J : ℂ) = ∫ x, A T x ∂P := by
    change Complex.ofReal (∫ y, ‖Y y‖^q ∂Q) = _
    have hYmc : Measurable (fun y : UpperEntries n => ((‖Y y‖^q : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp hYp
    rw [← integral_complex_ofReal,← hMap]
    calc
      _ = ∫ x, ((‖Y (f x)‖^q : ℝ) : ℂ) ∂P := integral_map hFM.aemeasurable hYmc.aestronglyMeasurable
      _ = _ := integral_congr_ae (ae_of_all _ fun x => (hA₀ x).symm)
  let R₁ := ((n : ℝ)*η^2)^(-α/8)
  let R₂ := (n : ℝ)^(-removalComparisonExponent p)
  let R₃ := 1/((n : ℝ)^(s/2)*η^(α/2))
  obtain ⟨⟨hA₁,hM₁⟩,⟨hA₂,hM₂⟩⟩ := hComp j j E η hη hHt hHeight hLo hUp
  have hθ := removalComparisonExponent_pos hα p
  have hPow : (n : ℝ)^(-4*removalComparisonExponent p) ≤ R₂ :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      (show -4*removalComparisonExponent p ≤ -removalComparisonExponent p by linarith)
  have hBound₂ := mul_le_mul_of_nonneg_left hPow (show 0 ≤ C*(Real.log n)^C from by positivity)
  let U₁ := angularProfileScalarMomentTransform (α/2) q z γ
  let U₂ := angularProfileAbsoluteMomentTransform (α/2) q z γ
  obtain ⟨hG₁,hG₂⟩ := hG j j E η hη hZ hHeight hLo hUp
  obtain ⟨hP₁,hP₂⟩ := integral_coupledStableCavity_moments_eq_gaussianProfile hα hs.1 hq p law j E η hη
  have hThird₁ : ‖(∫ x, M B x ∂P)-U₁‖ ≤ D*(Real.log n)^s*R₃ := by
    change ‖(∫ x, (B x)^(-(q : ℂ)) ∂P)-U₁‖ ≤ _
    simp only [Complex.ofReal_neg] at hP₁
    rw [hP₁]
    exact hG₁.trans_eq (by dsimp only [R₃]; ring)
  have hThird₂ : ‖(∫ x, A B x ∂P)-U₂‖ ≤ D*(Real.log n)^s*R₃ := by
    change ‖(∫ x, ((‖(B x)⁻¹‖^q : ℝ) : ℂ) ∂P)-U₂‖ ≤ _
    simp_rw [norm_inv,← Real.rpow_neg_eq_inv_rpow]
    rw [hP₂]
    exact hG₂.trans_eq (by dsimp only [R₃]; ring)
  have hF₁ : ‖(∫ x, M T x ∂P)-(∫ x, M S x ∂P)‖ ≤ C*(Real.log n)^C*R₁ := by
    refine (norm_integral_diff_le P hMI₀ hMI₁).trans ?_
    simpa only [hM₀,L,M,S,f] using hM₁
  have hF₂ : ‖(∫ x, M S x ∂P)-(∫ x, M B x ∂P)‖ ≤ C*(Real.log n)^C*R₂ :=
    (norm_integral_diff_le P hMI₁ hMI₂).trans (hM₂.trans hBound₂)
  have hF₃ : ‖(∫ x, A T x ∂P)-(∫ x, A S x ∂P)‖ ≤ C*(Real.log n)^C*R₁ := by
    refine (norm_integral_diff_le P (hAI T hMI₀) (hAI S hMI₁)).trans ?_
    simp_rw [hA₀, A, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hA₁
  have hF₄ : ‖(∫ x, A S x ∂P)-(∫ x, A B x ∂P)‖ ≤ C*(Real.log n)^C*R₂ := by
    refine (norm_integral_diff_le P (hAI S hMI₁) (hAI B hMI₂)).trans ?_
    simp_rw [A, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hA₂.trans hBound₂
  have hLog' : 1 ≤ Real.log n := hLog
  have hScale {a b v : ℝ} (ha : a ≤ K) (hb : b ≤ K) (hv : 0 ≤ v) :
      a*(Real.log n)^b*v ≤ K*(Real.log n)^K*v :=
    mul_le_mul_of_nonneg_right (mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hLog' hb)
      (Real.rpow_nonneg (zero_le_one.trans hLog') _) hK.le) hv
  have hFinal {a b c d : ℂ} (h₁ : ‖a-b‖ ≤ C*(Real.log n)^C*R₁)
      (h₂ : ‖b-c‖ ≤ C*(Real.log n)^C*R₂) (h₃ : ‖c-d‖ ≤ D*(Real.log n)^s*R₃) : ‖a-d‖ ≤ e := by
    calc
      ‖a-d‖ ≤ ‖a-b‖+‖b-c‖+‖c-d‖ := by simpa only [dist_eq_norm] using dist_triangle4 a b c d
      _ ≤ K*(Real.log n)^K*R₁+K*(Real.log n)^K*R₂+K*(Real.log n)^K*R₃ := by
        exact add_le_add (add_le_add (h₁.trans (hScale hCK hCK (by dsimp only [R₁]; positivity)))
          (h₂.trans (hScale hCK hCK (by dsimp only [R₂]; positivity))))
          (h₃.trans (hScale hDK hSK (by dsimp only [R₃]; positivity)))
      _ = e := by change _ = K*(Real.log n)^K*(R₁+R₂+R₃); ring
  rw [hI,hJ]
  exact ⟨hFinal hF₁ hF₂ hThird₁,hFinal hF₃ hF₄ hThird₂⟩

end LevyProbe
