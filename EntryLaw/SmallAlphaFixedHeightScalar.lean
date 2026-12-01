module

public import EntryLaw.SmallAlphaFixedHeightMoments
public import EntryLaw.SmallAlphaScalarResidual
public import Limiting.FixedPoint
import Mathlib.Analysis.Convex.Integral

/-! The finite scalar endpoint converges at each fixed positive height. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- The scalar fractional diagonal resolvent moment of the removal matrix. -/
def removedFractionalDiagonalMoment {α : ℝ} (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η q : ℝ) : ℂ :=
  ∫ x, (-Complex.I*diagonalResolvent x j E η)^(q:ℂ) ∂removedLawAtCutoff p law n

theorem smallAlphaGammaProfile_realEndpoint {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : 0 < s) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    (smallAlphaGammaProfile hα hs p law j E η hη).1 ⟨1,zero_le_one,le_rfl⟩ =
      (Real.Gamma (1-α/2):ℂ) * removedFractionalDiagonalMoment p law j E η (α/2) := by
  let a : AngularSegment := ⟨1,zero_le_one,le_rfl⟩
  change angularProfileValueEval a (smallAlphaGammaProfile hα hs p law j E η hη) = _
  unfold smallAlphaGammaProfile
  rw [← ofReal_smul_angularProfilePair,map_smul,angularProfileValueEval_integral
    (integrable_cavityAngularPower_diagonal _ _ _ _ _ _ _ _) a,smul_eq_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change angularPairing (-Complex.I*diagonalResolvent x j E η) (normalizedAngularDirection 1) ^
    (↑(α/2):ℂ) = _
  rw [show normalizedAngularDirection 1 = (1:ℂ) by
    apply Complex.ext <;> simp [normalizedAngularDirection]]
  simp [angularPairing]

private theorem scalarMomentTransform_gamma_mul_eq_phi {α : ℝ} (hα : α ∈ Ioo 0 2)
    (z y : ℂ) :
    scalarMomentTransform (α/2) (α/2) z ((Real.Gamma (1-α/2):ℂ)*y) = phi α z y := by
  have hβ₁ : α/2 < 1 := by linarith [hα.2]
  have hΓ : (Real.Gamma (1-α/2):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)).ne'
  rw [scalarMomentTransform_eq_laplaceMoment hβ₁,phi_eq_laplaceMoment]
  have hCancel : (Real.Gamma (1-α/2):ℂ)*y/(Real.Gamma (1-α/2):ℂ) = y := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hΓ,one_mul]
  rw [hCancel]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

private theorem removedFractionalDiagonalMoment_sector_bound {α : ℝ}
    (hα : α ∈ Ioo 0 2) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    sector (α/2) (removedFractionalDiagonalMoment p law j E η (α/2)) ∧
    ‖removedFractionalDiagonalMoment p law j E η (α/2)‖ ≤ η⁻¹ ^ (α/2) := by
  let β := α/2
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  let f (x : UpperEntries n) := (-Complex.I*diagonalResolvent x j E η)^(β:ℂ)
  let cap := η⁻¹ ^ β
  let P := removedLawAtCutoff p law n
  have hRight (x : UpperEntries n) : 0 < (-Complex.I*diagonalResolvent x j E η).re := by
    simpa [Complex.mul_re] using diagonalResolvent_im_pos x j E η hη
  have hBound (x : UpperEntries n) : ‖f x‖ ≤ cap := by
    dsimp only [f,cap]
    rw [Complex.norm_cpow_real,norm_mul,norm_neg,Complex.norm_I,one_mul]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (by simpa only [one_div] using (norm_diagonalResolvent_le_inv x j E η hη)) hβ.le
  have hCont : Continuous f := by
    apply continuous_iff_continuousAt.2
    intro x
    have hC := (continuous_resolventEntry j j E η hη.ne').const_mul (-Complex.I)
    have hPower : ContinuousAt (fun w : ℂ => w^(β:ℂ)) (-Complex.I*diagonalResolvent x j E η) :=
      (Complex.hasStrictDerivAt_cpow_const
        (Complex.mem_slitPlane_iff.2 (Or.inl (hRight x)))).hasDerivAt.continuousAt
    exact ContinuousAt.comp (f := fun t : UpperEntries n => -Complex.I*diagonalResolvent t j E η) hPower hC.continuousAt
  have hI : Integrable f P :=
    (integrable_const cap).mono' hCont.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ hBound)
  constructor
  · exact (convex_sector hβ hβ₁).integral_mem (isClosed_sector hβ hβ₁)
      (ae_of_all _ fun x => sectorInterior_sector hβ.le hβ₁.le
        (sectorInterior_cpow_pos hβ hβ₁ (hRight x))) hI
  · change ‖∫ x, f x ∂P‖ ≤ cap
    calc
      _ ≤ ∫ x, ‖f x‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UpperEntries n, cap ∂P := integral_mono hI.norm (integrable_const _) hBound
      _ = _ := by rw [integral_const,probReal_univ,one_smul]

private theorem tendsto_log_mul_nat_rpow_zero (K : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (Real.log n)^K * (n : ℝ)^(-a)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop K ha).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n => ?_)
  change (Real.log n)^K / (n:ℝ)^a = (Real.log n)^K*(n:ℝ)^(-a)
  rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

private theorem tendsto_scalarResidualRate_zero {α s : ℝ} (hα : α ∈ Ioo 0 2) (hs : 0 < s)
    (p : RemovalCutoff α) (K η : ℝ) :
    Tendsto (fun (n : ℕ) => K*(Real.log n)^K * (((n : ℝ)*η^2)^(-α/8)+
      (n : ℝ)^(-removalComparisonExponent p)+1/((n : ℝ)^(s/2)*η^(α/2)))) atTop (𝓝 0) := by
  have h1 := (tendsto_log_mul_nat_rpow_zero K (show 0 < α/8 by linarith [hα.1])).mul_const
    ((η^2)^(-α/8))
  have h2 := tendsto_log_mul_nat_rpow_zero K (removalComparisonExponent_pos hα p)
  have h3 := (tendsto_log_mul_nat_rpow_zero K (half_pos hs)).mul_const ((η^(α/2))⁻¹)
  have h := ((h1.add h2).add h3).const_mul K
  simp only [zero_mul,add_zero,mul_zero] at h
  apply h.congr
  intro n
  rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _),neg_div, one_div,mul_inv,
    ← Real.rpow_neg (Nat.cast_nonneg _)]
  ring

private theorem tendsto_removedFractionalDiagonalMoment_residual {α s q : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hq : 0 < q)
    (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
    (E η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => removedFractionalDiagonalMoment p law (j n) E η q -
      scalarMomentTransform (α/2) q ((E:ℂ)+(η:ℂ)*Complex.I)
        ((Real.Gamma (1-α/2):ℂ)*removedFractionalDiagonalMoment p law (j n) E η (α/2))) atTop
      (𝓝 0) := by
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  let β := α/2
  let u (n : ℕ) := removedFractionalDiagonalMoment p law (j n) E η q
  let v (n : ℕ) := scalarMomentTransform β q z
    ((Real.Gamma (1-β):ℂ)*removedFractionalDiagonalMoment p law (j n) E η β)
  obtain ⟨ε₀,hε₀,hMom⟩ := exists_removedLaw_fixedHeightMoments (H := ‖z‖) hα hη p law
  let ε := min ε₀ (min (s/(2*α)) ((1+‖z‖)⁻¹))
  have hε : ε ∈ Ioc (0:ℝ) 1 := ⟨lt_min hε₀.1 (lt_min
    (div_pos hs.1 (mul_pos zero_lt_two hα.1)) (by positivity)),
    (min_le_left _ _).trans hε₀.2⟩
  have hε₁ : ε ≤ ε₀ := min_le_left _ _
  have hε₂ : ε ≤ s/(2*α) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ (1+‖z‖)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hZ : ‖z‖ ≤ ε⁻¹ := calc
    _ ≤ 1+‖z‖ := by linarith
    _ ≤ _ := by
      have h := (inv_le_inv₀ (by positivity : 0 < (1+‖z‖)⁻¹) hε.1).2 hε₃
      rwa [inv_inv] at h
  have hPow : 0 < s/α-ε := by
    have hS : 0 < s/α := div_pos hs.1 hα.1
    rw [show 2*α = α*2 by ring,div_mul_eq_div_div] at hε₂
    linarith
  have hShift : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hHeight : ∀ᶠ m : ℕ in atTop, (m:ℝ)^(ε-s/α) ≤ η := by
    have h := ((tendsto_rpow_neg_atTop hPow).comp tendsto_natCast_atTop_atTop).eventually_le_const hη
    simpa only [Function.comp_apply,neg_sub] using h
  obtain ⟨K,_,hResidual⟩ := eventually_smallAlpha_scalarResidual hα hs hε hq p law
  let err (n : ℕ) := K*(Real.log (n+1:ℕ))^K * ((((n+1:ℕ):ℝ)*η^2)^(-α/8)+
    ((n+1:ℕ):ℝ)^(-removalComparisonExponent p)+1/(((n+1:ℕ):ℝ)^(s/2)*η^(α/2)))
  have hErr : Tendsto err atTop (𝓝 0) := (tendsto_scalarResidualRate_zero hα hs.1 p K η).comp hShift
  have hBound : ∀ᶠ n : ℕ in atTop, ‖u n-v n‖ ≤ err n := by
    filter_upwards [hShift.eventually hResidual,hShift.eventually hHeight] with n hRes hHt
    have hM := hMom (j n) E η le_rfl (by rfl)
    have hUpper := (inv_le_inv₀ hε₀.1 hε.1).2 hε₁
    have h := (hRes (j n) E η hη hZ hHt (hε₁.trans hM.1) (hM.2.trans hUpper)).1
    change ‖u n-angularProfileScalarMomentTransform β q z _‖ ≤ err n at h
    rwa [angularProfileScalarMomentTransform,smallAlphaGammaProfile_realEndpoint hα hs.1] at h
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hBound hErr)

/-- The finite scalar fractional moment identifies the manuscript's scalar
fixed point at every fixed positive height, without a PWIT input. -/
theorem tendsto_removedFractionalDiagonalMoment {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
    (E η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => removedFractionalDiagonalMoment p law (j n) E η (α/2)) atTop
      (𝓝 (fixedPoint α ((E:ℂ)+(η:ℂ)*Complex.I))) := by
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  let β := α/2
  let y (n : ℕ) := removedFractionalDiagonalMoment p law (j n) E η β
  let cap := η⁻¹ ^ β
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hResZero : Tendsto (fun n => y n-phi α z (y n)) atTop (𝓝 0) := by
    simpa only [β,z,y,scalarMomentTransform_gamma_mul_eq_phi hα] using
      tendsto_removedFractionalDiagonalMoment_residual hα hs hβ p law j E η hη
  let S : Set ℂ := Metric.closedBall 0 cap ∩ {w | sector β w}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_sector hβ hβ₁)
  have hMem (n : ℕ) : y n ∈ S := by
    obtain ⟨hSec,hCap⟩ := removedFractionalDiagonalMoment_sector_bound hα p law (j n) E η hη
    exact ⟨(Metric.mem_closedBall.2 (by simpa only [dist_zero_right] using hCap)),hSec⟩
  apply hS.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hMem)
  intro w hw hwC
  obtain ⟨f,hf,hFw⟩ := hwC.tendsto_subseq
  have hwRe : 0 ≤ w.re := ((sector_iff_abs_im_le hβ hβ₁ w).1 hw.2).1
  have hFw' : Tendsto (y ∘ f) atTop (𝓝[{v : ℂ | 0 ≤ v.re}] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hFw,Eventually.of_forall fun n =>
      ((sector_iff_abs_im_le hβ hβ₁ _).1 (hMem (f n)).2).1⟩
  have hφ := Filter.Tendsto.comp ((continuousOn_phi hα.1 hα.2 hz) w hwRe) hFw'
  have hL := hFw.sub hφ
  have hZero := hResZero.comp hf.tendsto_atTop
  have hwEq : phi α z w = w := (sub_eq_zero.mp (tendsto_nhds_unique hL hZero)).symm
  have hFix := fixedPoint_spec hα.1 hα.2 hz
  exact phi_sector_fixedPoint_unique hα.1 hα.2 hz hw.2 hFix.1 hwEq hFix.2

private theorem scalarMomentTransform_gamma_mul_eq_psi {α : ℝ} (hα : α ∈ Ioo 0 2)
    (z y : ℂ) :
    scalarMomentTransform (α/2) 1 z ((Real.Gamma (1-α/2):ℂ)*y) = psi α z y := by
  have hβ₁ : α/2 < 1 := by linarith [hα.2]
  have hΓ : (Real.Gamma (1-α/2):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)).ne'
  have hCancel : (Real.Gamma (1-α/2):ℂ)*y/(Real.Gamma (1-α/2):ℂ) = y := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hΓ,one_mul]
  rw [scalarMomentTransform_eq_laplaceMoment hβ₁,psi_eq_laplaceMoment,hCancel]
  simp only [Real.Gamma_one,Complex.ofReal_one,inv_one,one_mul,sub_self]

/-- The finite expected diagonal resolvent converges to the limiting
Stieltjes transform at every fixed positive height. -/
theorem tendsto_removedLaw_diagonalResolvent_mean {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
    (E η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => ∫ x, diagonalResolvent x (j n) E η ∂removedLawAtCutoff p law (n+1))
      atTop (𝓝 (stieltjes α ((E:ℂ)+(η:ℂ)*Complex.I))) := by
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  let β := α/2
  let y (n : ℕ) := removedFractionalDiagonalMoment p law (j n) E η β
  let u (n : ℕ) := removedFractionalDiagonalMoment p law (j n) E η 1
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hy := tendsto_removedFractionalDiagonalMoment hα hs p law j E η hη
  have hInside (w : ℂ) (hw : sector β w) : 0 ≤ w.re := ((sector_iff_abs_im_le hβ hβ₁ w).1 hw).1
  have hy' : Tendsto y atTop (𝓝[{v : ℂ | 0 ≤ v.re}] (fixedPoint α z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hy,Eventually.of_forall fun n =>
      hInside _ (removedFractionalDiagonalMoment_sector_bound hα p law (j n) E η hη).1⟩
  have hCont : ContinuousOn (psi α z) {v | 0 ≤ v.re} := by
    rw [show psi α z = (fun w => laplaceMoment β 0 z w) from funext (psi_eq_laplaceMoment α z)]
    exact (continuousOn_laplaceMoment (p := β) (r := 0) (a := z.im) (b := 0)
      hβ hβ₁ (by norm_num) hz.le le_rfl (Or.inl hz)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hw => ⟨le_rfl,hw⟩)
  have hPsiAt : Tendsto (psi α z) (𝓝[{v : ℂ | 0 ≤ v.re}] (fixedPoint α z))
      (𝓝 (psi α z (fixedPoint α z))) := hCont _ (hInside _ (fixedPoint_spec hα.1 hα.2 hz).1)
  have hψ : Tendsto (fun n => psi α z (y n)) atTop (𝓝 (psi α z (fixedPoint α z))) :=
    hPsiAt.comp hy'
  have hR : Tendsto (fun n => u n-psi α z (y n)) atTop (𝓝 0) := by
    simpa only [scalarMomentTransform_gamma_mul_eq_psi hα] using
      tendsto_removedFractionalDiagonalMoment_residual hα hs zero_lt_one p law j E η hη
  have hU : Tendsto u atTop (𝓝 (psi α z (fixedPoint α z))) := by
    simpa only [sub_add_cancel,zero_add] using hR.add hψ
  have hM := hU.const_mul Complex.I
  unfold stieltjes
  refine hM.congr fun n => ?_
  dsimp only [u]
  rw [removedFractionalDiagonalMoment,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [Complex.ofReal_one,Complex.cpow_one,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

end LevyProbe
