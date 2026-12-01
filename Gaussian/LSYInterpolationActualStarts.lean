module

public import Gaussian.InterpolationInitialCarrier
public import Gaussian.MatrixBrownianShiftedEigenvalueLaw
public import Gaussian.PolynomialSpectrumBound
public import Gaussian.NativeQuantileCumulatives

/-! The two actual initial Gaussian margins supply all data on one carrier event. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- Ordered eigenvalues have the same Euclidean operator norm bound. -/
theorem abs_ascendingGOEEigenvalue_le_symmetricFill_opNorm {n : ℕ}
    (x : UpperEntries n) (i : Fin n) :
    |ascendingGOEEigenvalue x i| ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ := by
  unfold ascendingGOEEigenvalue
  let j := (eigenvalueReindex n).symm i.rev
  have he : sortedEigenvalue x i.rev = eigenvalue x j := by
    simpa only [j,Equiv.apply_symm_apply] using sortedEigenvalue_reindex x j
  rw [he]
  exact abs_eigenvalue_le_symmetricFill_opNorm x j

/-- The rank envelope yields a uniform starting spectral cap. -/
theorem abs_finiteRank_sub_le_dimension {n : ℕ} (i j : Fin n) :
    |(i : ℝ)-(j : ℝ)| ≤ (n : ℝ) := by
  have hi₀ : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hi₁ : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
  have hj₁ : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.isLt.le
  exact abs_le.mpr ⟨by linarith only [hi₀,hj₁],by linarith only [hi₁,hj₀]⟩

/-- After adjoining the independent GOE comparison start, the two actual
Gaussian distributions obey the common rank match and broad pole bounds on
one event. Every coordinate of either starting vector also has a uniform norm bound. -/
theorem exists_eventually_lsy_interpolation_actual_startData
    {δ A q β D : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hq : 0 < q) (hq₁ : q < 1/4)
    (hβ : 0 < β) (hβ₁ : β < 1) (hD : 0 ≤ D) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
      (hB : ∀ ij, IsBrownianReal (B ij) P)
      (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
      (u : UpperEntries n) (G g : ℝ) (t₀ : ℝ≥0),
      0 < G → G ≤ 1 → (n : ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (n : ℝ)^δ*g ≤ (t₀ : ℝ) → (t₀ : ℝ) ≤ (n : ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      g ≤ G → 3*Real.sqrt (t₀ : ℝ) ≤ G/4 → (n : ℝ)^(β-1) ≤ G →
      ∀ (lo hi i₀ : Fin n) (p : ℝ) (X Y : ℝ → ℝ),
      p ∈ Icc (0 : ℝ) 1 → i₀.val = (n-1)/2 →
      (∀ i ∈ Icc lo hi, X i = freeClassicalLocation u (t₀ : ℝ) i ∧ |X i| ≤ q*G ∧ |Y i| ≤ q*G ∧
        semicircleCumulativeMass (Y i) = ((i : ℝ)+p)/(n : ℝ)) →
      let Q := P.prod (goe n)
      let x (ω : Ω × UpperEntries n) := matrixBrownianShiftedEigenvalues B u t₀ 0 ω.1
      let y (ω : Ω × UpperEntries n) := ascendingGOEEigenvalue ω.2
      ∃ good : Set (Ω × UpperEntries n), NullMeasurableSet good Q ∧ Q.real goodᶜ ≤ (n : ℝ)^(-D) ∧
        ∀ ω ∈ good,
          (∀ i ∈ Icc lo hi, |x ω i-X i| ≤ (n : ℝ)^(β-1) ∧ |y ω i-Y i| ≤ (n : ℝ)^(β-1)) ∧
          (∀ η ≥ G, (stieltjesVector (x ω) ⟨0,η⟩).im ≤ 2*A ∧ (stieltjesVector (y ω) ⟨0,η⟩).im ≤ 3) ∧
          (∀ η ∈ Icc G 11, 1/(3*A) ≤ (stieltjesVector (x ω) ⟨0,η⟩).im) ∧
          (∀ i, |y ω i| ≤ C*(|(i : ℝ)-(i₀ : ℝ)|/(n : ℝ)+(n : ℝ)^(β-1))) ∧
          (∀ i, |x ω i| ≤ (n : ℝ)^A+1 ∧ |y ω i| ≤ 2*C) := by
  let D' := D+1
  have hd : 0 ≤ D' := by unfold D'; positivity
  obtain ⟨C,hC,hGOE⟩ := exists_eventually_goe_initialInterpolationData hβ hβ₁ (D := D')
  refine ⟨C,hC,?_⟩
  filter_upwards [hGOE,eventually_exists_gaussianFrom_initialDeformedData hδ hA hq
    (hq₁.trans (by norm_num)) hβ hd,eventually_ge_atTop (2 : ℕ)] with n hGOE hDeform hn
  intro Ω _ P _ B hB hInd u G g t₀ hG hG₁ hg hReg ht₀ ht₁ hDiag hgG hSqrt hbg lo hi i₀ p X Y hp hi₀
    hChart Q x y
  let N := (n : ℝ)
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := by linarith only [hN₂]
  have hN₁ : 1 ≤ N := by linarith only [hN₂]
  obtain ⟨SX,hSX,hXT,hX⟩ := hDeform u G g (t₀ : ℝ) hG hG₁ hg hReg ht₀ ht₁ hDiag
  obtain ⟨SY,hSY,hYT,hY⟩ := hGOE
  let M := matrixBrownianShiftedUpper B u t₀ 0
  have hLaw : HasLaw M (gaussianFrom u (t₀ : ℝ)) P := by
    simpa only [add_zero] using hasLaw_matrixBrownianShiftedUpper hB hInd u t₀ (t := 0) le_rfl
  have hP : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) Q P := measurePreserving_fst
  have hQ : MeasurePreserving (Prod.snd : Ω × UpperEntries n → UpperEntries n) Q (goe n) := measurePreserving_snd
  have hLawX := hLaw.fun_comp hP.hasLaw
  let good := {ω : Ω × UpperEntries n | M ω.1 ∈ SX ∧ ω.2 ∈ SY}
  refine ⟨good,?_,?_,?_⟩
  · exact (hLawX.aemeasurable.nullMeasurableSet_preimage hSX).inter (hSY.preimage hQ.measurable).nullMeasurableSet
  · refine (measureReal_joint_start_failure_le_of_hasLaw hLawX hQ.hasLaw hSX hSY).trans ?_
    refine (add_le_add hXT hYT).trans ?_
    change N^(-D')+N^(-D') ≤ N^(-D)
    rw [show -D'=-D-1 by unfold D'; ring,Real.rpow_sub hN,Real.rpow_one,← add_div,div_le_iff₀ hN]
    linarith only [mul_le_mul_of_nonneg_right hN₂ (show 0 ≤ N^(-D) by positivity)]
  intro ω hω
  obtain ⟨hWeyl,hCluster₀⟩ := hX (M ω.1) hω.1
  obtain ⟨hCluster₁,hBroad,hEnv⟩ := hY ω.2 hω.2
  have hRange : q*G ≤ 1/2 := (mul_le_of_le_one_right hq.le hG₁).trans (hq₁.le.trans (by norm_num))
  have hx : x ω = ascendingGOEEigenvalue (M ω.1) := rfl
  have hBroadX := initialDeformedData_centerPoisson_bounds (Nat.zero_lt_of_lt i₀.isLt) u (M ω.1)
    hG hG₁ hgG hA hReg hWeyl hSqrt
  have hPow : (n : ℝ)^(β-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (sub_nonpos.mpr hβ₁.le)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hX,hXb,hYb,hS⟩ := hChart i hi
    exact ⟨by
      rw [hx,hX]
      apply hCluster₀ i
      rw [← hX]
      exact abs_le.mp hXb,
      hCluster₁ i (Y i) p (hYb.trans hRange) hp hS⟩
  · exact fun η hη => ⟨hBroadX.1 η hη,hBroad ⟨0,η⟩ (hbg.trans hη)⟩
  · exact hBroadX.2
  · intro i
    change |ascendingGOEEigenvalue ω.2 i| ≤ C*(|(i : ℝ)-(i₀.val : ℝ)|/N+N^(β-1))
    rw [hi₀]
    exact hEnv i
  · intro i
    have hU := (abs_ascendingGOEEigenvalue_le_symmetricFill_opNorm u i).trans hReg.2.1
    have hDisp := hWeyl i
    have hSmall : 3*Real.sqrt (t₀ : ℝ) ≤ 1 := hSqrt.trans (by linarith only [hG₁])
    have hBound := abs_sub_le (x ω i) (ascendingGOEEigenvalue u i) 0
    simp only [sub_zero] at hBound
    have hWI : |x ω i-ascendingGOEEigenvalue u i| ≤ 1 := hDisp.trans hSmall
    refine ⟨hBound.trans ((add_le_add hWI hU).trans_eq (add_comm _ _)),?_⟩
    have he : |y ω i| ≤ C*(|(i : ℝ)-(i₀ : ℝ)|/N+N^(β-1)) := by
      change |ascendingGOEEigenvalue ω.2 i| ≤ C*(|(i : ℝ)-(i₀.val : ℝ)|/N+N^(β-1))
      rw [hi₀]
      exact hEnv i
    have hFin : |(i : ℝ)-(i₀ : ℝ)|/N ≤ 1 := (div_le_one hN).2 (abs_finiteRank_sub_le_dimension i i₀)
    exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add hFin hPow) hC.le).trans_eq (by ring))

end LevyProbe
