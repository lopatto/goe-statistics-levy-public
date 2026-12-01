module

public import Gaussian.DysonPaddedRigidityMargins
public import Gaussian.InterpolationCDFSupportPower
public import Gaussian.InterpolationInitialClassicalLabelScaled
public import Gaussian.LSYInterpolationActualRigidityCore

/-! A.8 for Appendix C's actual padded full-rank law and native cell offset. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A simultaneous padded trace law, the physical initial poles,
and polynomial support give actual padded rigidity for the LSY v4
time-zero quantile predicate on the same realization. -/
theorem eventually_measureReal_dysonPadded_actualRigidity_of_localLaw
    {δ β ε σ q q' a d l L K U P A W D : ℝ}
    (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ₁ : β < 1/2) (hε : 0 < ε)
    (hσ : 0 < σ) (hσe : σ < min (ε/2) (1/4))
    (hq : 0 < q) (hqq' : q < q') (hq' : q' < 1)
    (ha : 0 < a) (hd : 0 < d) (hl : 0 < l) (hL : 0 < L)
    (hK : 0 < K) (hU : 0 ≤ U) (hP : 0 ≤ P) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (k : ℕ) (hkA : A+2 ≤ (k:ℝ)) (hk₄ : 4 ≤ (k:ℝ)) :
    let D₀ := D+2
    ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {lo hi : Fin (2*n+1)} (h : lo < hi) {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1)
    (ψ : ℝ → ℝ → ℝ) (v : ℝ → Ω → Fin (2*n+1) → ℝ) (z : Ω → ℝ → ℝ → Fin (2*n+1) → ℝ)
    (G g t₀ T : ℝ) (hG : 0 < G) (hG₁ : G ≤ 1)
    (hg : ((n+1:ℕ):ℝ)^(δ-1) ≤ g) (ht₀ : ((n+1:ℕ):ℝ)^δ*g ≤ t₀)
    (ht₁ : t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2) (hT : 0 ≤ T) (hTime : T ≤ t₀),
    let κ := dysonPaddedEnergyScale n
    let M := ((2*n+1:ℕ):ℝ)
    let R := κ*G
    let S := κ*T
    let t₀' := κ*t₀
    let μ := fun ω α => interpolationReferenceMeasure p lo hi (ψ α) (v α ω)
    let cap := M^A+M^2
    ∀ {good : Set Ω},
    (∀ α ∈ Icc (0:ℝ) 1, Continuous (ψ α) ∧
      StrictMonoOn (ψ α) (Icc (lo:ℝ) (hi:ℝ)) ∧ ψ α lo ≤ -(a*R) ∧ a*R ≤ ψ α hi ∧
      (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), |ψ α u| ≤ R) ∧
      ∀ u ∈ Ioo (lo:ℝ) (hi:ℝ), DifferentiableAt ℝ (ψ α) u ∧
        deriv (ψ α) u ∈ Icc (l/M) (L/M)) →
    Q.real goodᶜ ≤ M^(-D₀) →
    (∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1, Monotone (v α ω) ∧
      (∀ i ∈ Icc lo hi, |v α ω i-ψ α i| ≤ M^(β-1)) ∧
      (∀ i, |v α ω i| ≤ cap) ∧
      (∀ s ∈ Icc (0:ℝ) S, Monotone (z ω α s) ∧ ∀ i, |z ω α s i| ≤ cap) ∧
      ∀ E ∈ Icc (q'*ψ α lo) (q'*ψ α hi), ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ Real.sqrt t₀' →
        (spectralMeasureStieltjes (μ ω α) w).im ≤ U ∧
        ‖∫ x, (spectralCauchyKernel w x)^2 ∂(μ ω α)‖ ≤ P/t₀' ∧
        ∀ y ∈ Ioc (0:ℝ) (d*R), K*y ≤ (μ ω α).real (Icc (w.re-y) (w.re+y))) →
    Q.real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) S,
      ∃ E ∈ Icc (q'*ψ α lo) (q'*ψ α hi), ∃ η ∈ Icc (M^(σ-1)) (M^k),
      let w := (E:ℂ)+(η:ℂ)*Complex.I
      W*M^σ/(M*η) < ‖stieltjesVector (z ω α s) w-freeSpectralMeasureStieltjes (μ ω α) s w‖} ≤ M^(-D₀) →
    Q.real {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) S, ∃ i : Fin (2*n+1),
      ∃ hμ : IsProbabilityMeasure (μ ω α), let _ := hμ
      let γ := fun s => classicalSpectralLocation (fun E => (freeSpectralMeasureLaw (μ ω α) s).real (Iic E))
        (((i:ℝ)+p)/M)
      γ 0 ∈ Icc (q*ψ α lo) (q*ψ α hi) ∧ M^(ε-1) < |z ω α s i-γ s|} ≤ M^(-D) := by
  intro D₀
  let e := min (ε/2) (1/4 : ℝ)
  let ε₀ := (σ+e)/2
  let r₀ := (q'-q)*a/4
  let c := min (1/L) (K/(2*Real.pi))
  have he : 0 < e := hσ.trans hσe
  have he₁ : e < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have heε : e < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hσ₀ : σ < ε₀ := by unfold ε₀; linarith only [hσe]
  have h₀e : ε₀ < e := by unfold ε₀; linarith only [hσe]
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have hMNat : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  have hCast : Tendsto (fun n : ℕ => ((2*n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hMNat
  have hσ₁ : σ < 1 := hσe.trans (he₁.trans (by norm_num))
  have hMicro := ((tendsto_rpow_neg_atTop (sub_pos.mpr hσ₁)).comp hCast).eventually_le_const
    (by norm_num : 0 < (1/2 : ℝ))
  have hError := ((tendsto_rpow_neg_atTop (sub_pos.mpr h₀e)).comp hCast).eventually_lt_const hc
  have hCDF := hMNat.eventually
    (eventually_interpolationAbsoluteCDF_error_le_of_polynomial_support hA hU hW hσ hσ₀ k hkA hk₄)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_dysonPadded_rigidity_margins hδ hβ hβ₁ he.le he₁ hq' ha hd hc
      (div_nonneg hU Real.pi_pos.le) hr₀,hMicro,hError,hCDF]
    with n hn hMargins hMicro hError hCDF
  intro Ω _ Q _ lo hi h p hp ψ v z G g t₀ T hG hG₁ hg ht₀ ht₁ hT hTime
    κ M R S t₀' μ cap good hChart hGoodP hGood hTrace
  have hN₁ : 1 ≤ ((n+1:ℕ):ℝ) := Nat.one_le_cast.mpr (by omega)
  have hM₂ : 2 ≤ M := by unfold M; exact_mod_cast (show 2 ≤ 2*n+1 by omega)
  have hM₁ : 1 ≤ M := by linarith only [hM₂]
  have hM : 0 < M := by linarith only [hM₂]
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκ₁ : κ ≤ 1 := (dysonPaddedEnergyScale_bounds n).2
  have hR : 0 < R := mul_pos hκ hG
  have hR₁ : R ≤ 1 := (mul_le_of_le_one_left hG.le hκ₁).trans hG₁
  have hT' : 0 ≤ S := mul_nonneg hκ.le hT
  have ht : S ≤ t₀' := mul_le_mul_of_nonneg_left hTime hκ.le
  have hS₁ : S ≤ 1 := by
    refine (mul_le_of_le_one_left hT hκ₁).trans (hTime.trans (ht₁.trans ?_))
    have hPow := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le)
    have hG₂ := pow_le_pow_left₀ hG.le hG₁ 2
    exact mul_le_one₀ hPow (sq_nonneg G) (by simpa only [one_pow] using hG₂)
  obtain ⟨hMatch,hRoot,hMove,hMargin⟩ := hMargins G g t₀ T hG hG₁ hg ht₀ ht₁ hT hTime
  let y := M^(σ-1)
  let Y := M^k
  let B := W*M^σ/M
  let Rcap := cap+1
  have hy : 0 < y := by unfold y; positivity
  have hy₁ : y ≤ 1/2 := by
    simpa only [y,M,Function.comp_apply,neg_sub] using hMicro
  have hY : 2*y ≤ Y := (by linarith only [hy₁] : 2*y ≤ 1).trans (one_le_pow₀ hM₁)
  have heM : 0 < M^(e-1) := by positivity
  have hError' : M^(ε₀-1) < c*M^(e-1) := by
    have hG := mul_lt_mul_of_pos_right
      (show M^(ε₀-e) < c from by simpa only [M,Function.comp_apply,neg_sub] using hError) heM
    rwa [← Real.rpow_add hM,show ε₀-e+(e-1)=ε₀-1 by ring] at hG
  let Fail := {ω | ∃ α ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) S,
    ∃ E ∈ Icc (q'*ψ α lo) (q'*ψ α hi), ∃ η ∈ Icc y Y, let w := (E:ℂ)+(η:ℂ)*Complex.I
    W*M^σ/(M*η) < ‖stieltjesVector (z ω α s) w-freeSpectralMeasureStieltjes (μ ω α) s w‖}
  have hTail : Q.real (goodᶜ ∪ Fail) ≤ M^(-D) := by
    refine ((measureReal_union_le _ _).trans (add_le_add hGoodP hTrace)).trans ?_
    rw [show -D₀ = -D-2 by unfold D₀; ring,Real.rpow_sub hM,Real.rpow_two,← add_div,
      div_le_iff₀ (show 0 < M^2 by positivity)]
    have hN' : (2 : ℝ) ≤ M^2 := (by norm_num : (2 : ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) hM₂ 2)
    nlinarith only [mul_le_mul_of_nonneg_right hN' (show 0 ≤ M^(-D) by positivity)]
  refine (measureReal_mono ?_).trans hTail
  rintro ω ⟨α,hα,s,hs,i,hProb,hγ₀,hBad⟩
  by_contra hNone
  have hω : ω ∈ good := by
    by_contra hc
    exact hNone (Or.inl hc)
  have hFail : ω ∉ Fail := fun hb => hNone (Or.inr hb)
  obtain ⟨hCont,hStrict,hLend,hRend,hφ,hDφ⟩ := hChart α hα
  obtain ⟨hSort,hInitMatch,hVcap,hPath,hPole⟩ := hGood ω hω α hα
  let J := Icc (q'*ψ α lo) (q'*ψ α hi)
  have hRcap : 0 ≤ cap := by unfold cap; positivity
  have hCap₁ : 1 ≤ cap := (Real.one_le_rpow hM₁ hA).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hφcap (j : ℝ) (hj : j ∈ Icc (lo:ℝ) (hi:ℝ)) : |ψ α j| ≤ cap :=
    ((hφ j hj).trans hR₁).trans hCap₁
  have hDer (j : ℝ) (hj : j ∈ Ioo (lo:ℝ) (hi:ℝ)) :
      HasDerivAt (ψ α) (deriv (ψ α) j) j ∧ 0 < deriv (ψ α) j ∧ deriv (ψ α) j ≤ L/M :=
    ⟨(hDφ j hj).1.hasDerivAt,(div_pos hl hM).trans_le (hDφ j hj).2.1,(hDφ j hj).2.2⟩
  obtain ⟨hIdx,hγeq⟩ := interpolationReference_classicalLocation_eq_chart_of_scaledInitialBulk
    hp.1.le hp.2 h hCont.measurable hCont.continuousOn hStrict hSort hqq' hq' (mul_pos ha hR) hL
    (by simpa only [mul_assoc] using hMatch) ⟨hLend,hRend⟩
    (hInitMatch lo ⟨le_rfl,h.le⟩) (hInitMatch hi ⟨h.le,le_rfl⟩) hDer hRcap hφcap hVcap i
    (add_pos_of_nonneg_of_pos (by positivity) hp.1) hγ₀
  have hLoc : ψ α i ∈ Icc (q*ψ α lo) (q*ψ α hi) := by rw [← hγeq]; exact hγ₀
  have hAbs (E : ℝ) (hE : E ∈ J) : |E| ≤ 1 := by
    have hLo : (lo:ℝ) ≤ (hi:ℝ) := by exact_mod_cast h.le
    have hLow := (abs_le.mp (hφ lo ⟨le_rfl,hLo⟩)).1
    have hHigh := (abs_le.mp (hφ hi ⟨hLo,le_rfl⟩)).2
    have hqp : 0 ≤ q' := (hq.trans hqq').le
    have hMult := mul_le_of_le_one_left hR.le hq'.le
    exact abs_le.mpr ⟨by nlinarith only [hE.1,mul_le_mul_of_nonneg_left hLow hqp,hMult,hR₁],
      by nlinarith only [hE.2,mul_le_mul_of_nonneg_left hHigh hqp,hMult,hR₁]⟩
  have hBound (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) (E : ℝ) (hE : E ∈ J) (i : Fin (2*n+1)) :
      |z ω α s i-E| ≤ Rcap :=
    (abs_sub _ _).trans (add_le_add ((hPath s hs).2 i) (hAbs E hE))
  have hMeasure (E : ℝ) (hE : E ∈ J) : ∀ᵐ x ∂(μ ω α), |x-E| ≤ Rcap := by
    exact (ae_abs_le_interpolationReferenceMeasure hp.1.le hp.2 h.le hCont.measurable (v α ω)
      hRcap hφcap hVcap).mono fun x hx => (abs_sub _ _).trans (add_le_add hx (hAbs E hE))
  have hBudget (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :=
    hCDF s ⟨hs.1,hs.2.trans hS₁⟩ Rcap (le_rfl : Rcap ≤ M^A+M^2+1)
  have hTrace' (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) (E : ℝ) (hE : E ∈ J) (η : ℝ) (hη : η ∈ Icc y Y) :
      let w := (E:ℂ)+(η:ℂ)*Complex.I
      ‖stieltjesVector (z ω α s) w-freeSpectralMeasureStieltjes (μ ω α) s w‖ ≤ B/η :=
    le_of_not_gt fun hb => hFail ⟨α,hα,s,hs,E,hE,η,hη,by simpa only [B,div_div] using hb⟩
  obtain ⟨_,hRigidity⟩ := lsy_interpolationActualRank_rigidity_of_localLaw
    (show p ∈ Icc (0:ℝ) 1 from ⟨hp.1.le,hp.2⟩) h hCont.measurable hCont.continuousOn hStrict hSort
    (X := z ω α) hqq' hq' ha hR hL hMatch hT' ht ⟨hLend,hRend⟩ hInitMatch hDer
    hRoot hK hU (by
      exact div_nonneg hP (show 0 ≤ t₀' from hT'.trans ht)) hy hY
    (by positivity : 0 ≤ B) heM (by simpa only [r₀,mul_assoc] using hMove) hError' hMargin hBudget hPole
    (fun s hs => (hPath s hs).1) hBound hMeasure hTrace' i (Ioo_subset_Icc_self hIdx) hLoc
  exact (not_lt_of_ge ((hRigidity s hs).trans
    (Real.rpow_le_rpow_of_exponent_le hM₁ (sub_le_sub_right heε.le 1)))) hBad

end LevyProbe
