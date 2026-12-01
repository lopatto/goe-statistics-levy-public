module

public import EntryLaw.SmallAlphaResidualAssembly
public import EntryLaw.SmallAlphaScalarResidual
public import Limiting.AngularArcNorm

/-! The full finite small-energy estimate in the manuscript's original arc norm. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- `sspzrrpzgamma` for the standalone removal cutoff. The weighted branch uses the
explicit analytical realization and Lipschitz hypotheses for the angular operator.
The two scalar residuals, the positivity bound, and the diagonal tail are native. -/
theorem eventually_smallAlpha_approximateFixedPoint {α s ε q : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hε : ε ∈ Ioc 0 1) (hq : 0 < q)
    (p : RemovalCutoff α) (law : EntryLaw α) (U : ℂ → AngularProfilePair → AngularProfilePair)
    (hU : IsWeightedAngularUpsilon (α/2) (show 1-α/2+s < 1 by linarith [hs.2]) U)
    (hLip : UniformPositiveAngularLipschitz (show 1-α/2+s < 1 by linarith [hs.2]) ε U) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (j : Fin n) (E η : ℝ) (hη : 0 < η), ‖(E : ℂ)+(η : ℂ)*Complex.I‖ ≤ ε⁻¹ →
      (n : ℝ)^(ε-s/α) ≤ η →
      let Q := removedLawAtCutoff p law n
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂Q) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂Q) ≤ ε⁻¹ →
      let β := α/2
      let r := 1-β+s
      let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
      let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
      let I := ∫ x, (-Complex.I*diagonalResolvent x j E η)^((q : ℝ) : ℂ) ∂Q
      let J := ∫ x, ‖diagonalResolvent x j E η‖^q ∂Q
      let e := K*(Real.log n)^K * (((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-removalComparisonExponent p)+
        1/((n : ℝ)^(s/2)*η^(α/2)))
      angularArcWeightedNorm β r (γ-U z γ) ≤ e ∧
      ‖I-angularProfileScalarMomentTransform β q z γ‖ ≤ e ∧
      ‖(J : ℂ)-angularProfileAbsoluteMomentTransform β q z γ‖ ≤ e ∧
      K⁻¹ ≤ sInf (range fun u : AngularUnitArc => (angularArcProfileComponents β r γ u).1.re) ∧
      Q.real {x | ∃ i : Fin n, K*(Real.log n)^K < ‖diagonalResolvent x i E η‖} <
        K*Real.exp (-(Real.log n)^2/K) := by
  obtain ⟨W,hW,hWeighted⟩ := eventually_smallAlpha_weightedResidual hα hs hε p law U hU hLip
  obtain ⟨S,hS,hScalar⟩ := eventually_smallAlpha_scalarResidual hα hs hε hq p law
  obtain ⟨D,hD,hDiag⟩ := eventually_smallAlpha_cavity_tails_and_max hα hs hε p law
  let β := α/2
  let r := 1-β+s
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  have hr : 0 ≤ r := by dsimp only [r]; linarith [hs.1]
  have hR : 0 ≤ r+β-1 := by dsimp only [r]; linarith [hs.1]
  have hR₁ : r+β-1 ≤ 1 := by dsimp only [r,β]; linarith [hs.2,hα.2]
  let c := Real.Gamma (1-β)*Real.cos (Real.pi*β/2)*ε
  have hc : 0 < c := by
    apply mul_pos _ hε.1
    apply mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁))
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [mul_pos Real.pi_pos hβ],
      by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hβ₁)]⟩
  let K := max (max (12*W) S) (max (2*D) c⁻¹)
  have hWK : 12*W ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hSK : S ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hDK : 2*D ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCK : c⁻¹ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hW' : W ≤ K := (show W ≤ 12*W by linarith).trans hWK
  have hD' : D ≤ K := (show D ≤ 2*D by linarith).trans hDK
  have hK : 0 < K := hW.trans_le hW'
  refine ⟨K,hK,?_⟩
  filter_upwards [hWeighted,hScalar,hDiag,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hWeighted hScalar hDiag hLog
  intro j E η hη hZ hHeight Q hLo hUp β' r' γ z I J e
  let R := ((n : ℝ)*η^2)^(-α/8)+(n : ℝ)^(-removalComparisonExponent p)+1/((n : ℝ)^(s/2)*η^(α/2))
  have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
  have hLog' : 1 ≤ Real.log n := hLog
  have hScale (a b : ℝ) (ha : a ≤ K) (hb : b ≤ K) : a*(Real.log n)^b ≤ K*(Real.log n)^K :=
    mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hLog' hb) (Real.rpow_nonneg (zero_le_one.trans hLog') _) hK.le
  obtain ⟨hI,hJ⟩ := hScalar j E η hη hZ hHeight hLo hUp
  have hsBound : S*(Real.log n)^S*R ≤ e := mul_le_mul_of_nonneg_right (hScale S S hSK hSK) hR₀
  have hWeighted' := hWeighted j E η hη hZ hHeight hLo hUp
  have hArc : angularArcWeightedNorm β r (γ-U z γ) ≤ e := by
    calc
      _ ≤ 12*‖γ-U z γ‖ := angularArcWeightedNorm_le hβ.le hβ₁.le hr hR hR₁ _
      _ ≤ 12*(W*(Real.log n)^W*R) := mul_le_mul_of_nonneg_left hWeighted' (by norm_num)
      _ = (12*W)*(Real.log n)^W*R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hScale _ _ hWK hW') hR₀
  refine ⟨hArc,hI.trans hsBound,hJ.trans hsBound,?_,?_⟩
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨u,rfl⟩
    have hInv : K⁻¹ ≤ c := by
      have h := (inv_le_inv₀ hK (inv_pos.mpr hc)).2 hCK
      simpa only [inv_inv] using h
    exact hInv.trans (angularDiagonalMean_re_lower_on_arc hβ hβ₁ hs.1 hε.1 Q j E η hη hLo u).2
  · have hTail := (hDiag j E η hη hHeight hLo hUp).2
    have hSub : {x | ∃ i : Fin n, K*(Real.log n)^K < ‖diagonalResolvent x i E η‖} ⊆
        {x | ∃ i : Fin n, D*(Real.log n)^D < ‖diagonalResolvent x i E η‖} := by
      rintro x ⟨i,hi⟩
      exact ⟨i,(hScale D D hD' hD').trans_lt hi⟩
    have hExp : Real.exp (-(Real.log n)^2/(2*D)) ≤ Real.exp (-(Real.log n)^2/K) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hDK)
    exact ((measureReal_mono hSub).trans_lt hTail).trans_le
      (mul_le_mul hD' hExp (Real.exp_nonneg _) hK.le)

end LevyProbe
