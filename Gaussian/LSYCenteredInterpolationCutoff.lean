module

public import Gaussian.InterpolationCutoffUpper
public import Gaussian.LSYInterpolationCutoffScale
public import Gaussian.NativeDensitySecondBounds
public import Gaussian.NativeInitialRankBracketing
public import Gaussian.NearestClassicalRank
public import Gaussian.SemicircleCumulativeSymmetry
import Gaussian.SemicircleSpectralMeasure
import Mathlib.Analysis.Real.Pi.Bounds

/-! The actual Appendix A centered cutoff and its inverse-label chart.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory

namespace LevyProbe

/-- A cap-ten regular diagonal is also regular through height one. -/
theorem regularAt_height_one_of_ten {n : ℕ} {u : UpperEntries n} {E G g A : ℝ}
    (h : RegularAt u E G g 10 A) : RegularAt u E G g 1 A :=
  ⟨h.1,h.2.1,fun F η hBox => h.2.2 F η
    ⟨hBox.1,hBox.2.1,hBox.2.2.1,hBox.2.2.2.trans (by norm_num)⟩⟩

/-- The original time window has at least square-root macroscopic width
in units of the mean spacing. -/
theorem inv_dimension_le_lsy_bulk_sq {n : ℕ} (hn : 0 < n) {δ g G t₀ : ℝ}
    (hδ : 0 ≤ δ) (hg : (n : ℝ)^(δ-1) ≤ g) (ht₀ : (n : ℝ)^δ*g ≤ t₀)
    (ht₁ : t₀ ≤ (n : ℝ)^(-δ)*G^2) :
    (n : ℝ)⁻¹ ≤ G^2 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  calc
    (n : ℝ)⁻¹ = (n : ℝ)^(-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ (n : ℝ)^(2*δ-1) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hδ])
    _ = (n : ℝ)^δ*((n : ℝ)^(δ-1)) := by rw [← Real.rpow_add hN]; congr 1; ring
    _ ≤ (n : ℝ)^δ*g := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hN.le _)
    _ ≤ t₀ := ht₀
    _ ≤ (n : ℝ)^(-δ)*G^2 := ht₁
    _ ≤ 1*G^2 := mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hN₁
      (neg_nonpos.mpr hδ)) (sq_nonneg _)
    _ = G^2 := one_mul _

/-- The native classical label is the quantile of the real primitive with
the rank offset used in both the deformed and semicircle grids. -/
theorem freeClassicalLocation_eq_classicalSpectralLabel {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    freeClassicalLocation u t i =
      classicalSpectralLabel (fun E : ℝ => freeBranchCDF (eigenvalue u) ht (E : ℂ))
        (n : ℝ) (if Even n then 1 else 1/2) i := by
  intro hNE
  let _ : Nonempty (Fin n) := hNE
  have h : (fun E : ℝ => freeBranchCDF (eigenvalue u) ht (E : ℂ)) =
      fun E => ∫ x in Iic E, freeDensity u t x :=
    funext (freeBranchCDF_eq_integral_Iic_freeDensity hn u ht)
  rw [h]
  rfl

/-- The true symmetric cutoff of the median-centered source has a fixed
energy margin and remains strictly inside the open label chart. -/
theorem eventually_lsy_centeredInterpolationCutoff {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let c := min ((1/A)/Real.pi) (1/(2*Real.pi))
    let C := max (A/Real.pi) (1/Real.pi)
    let q := min (1/8 : ℝ) (c/(8*C))
    0 < c ∧ 0 < C ∧ 0 < q ∧ q < 1/4 ∧
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (u : UpperEntries n) (G g t₀ : ℝ),
      0 < G → G ≤ 1 → (n : ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (n : ℝ)^δ*g ≤ t₀ → t₀ ≤ (n : ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ (ht₀ : 0 < t₀) (i₀ : Fin n),
      i₀.val = (n-1)/2 → freeClassicalLocation u t₀ i₀ = 0 →
      let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      let F := fun E : ℝ => freeBranchCDF (eigenvalue u) ht₀ (E : ℂ)
      let p := if Even n then (1 : ℝ) else 1/2
      let X := classicalSpectralLabel F (n : ℝ) p
      let Y := classicalSpectralLabel semicircleCumulativeMass (n : ℝ) p
      let r := q*G
      ∃ k : ℕ, ∃ lo hi : Fin n, lo < hi ∧ lo ≤ i₀ ∧ i₀ ≤ hi ∧
        (lo : ℝ) = (i₀ : ℝ)-(k : ℝ) ∧ (hi : ℝ) = (i₀ : ℝ)+(k : ℝ) ∧
        symmetricBulkCutoffAdmissible F semicircleCumulativeMass (n : ℝ) p i₀ r k ∧
        (∀ j ≤ (n-1)/2, symmetricBulkCutoffAdmissible F semicircleCumulativeMass (n : ℝ) p i₀ r j → j ≤ k) ∧
        c*(n : ℝ)*r/4 ≤ (k : ℝ) ∧
        Icc (lo : ℝ) (hi : ℝ) ⊆ Ioo ((i₀ : ℝ)-(n : ℝ)*(c*(G/4))) ((i₀ : ℝ)+(n : ℝ)*(c*(G/4))) ∧
        (∀ x ∈ Icc (lo : ℝ) (hi : ℝ),
          X x ∈ Icc (-r) r ∧ F (X x) = (x+p)/(n : ℝ) ∧
          Y x ∈ Icc (-r) r ∧ semicircleCumulativeMass (Y x) = (x+p)/(n : ℝ)) ∧
        X lo ≤ -(c*r/(4*C)) ∧ c*r/(4*C) ≤ X hi ∧
        Y lo ≤ -(c*r/(4*C)) ∧ c*r/(4*C) ≤ Y hi := by
  intro c C q
  have hA₀ := zero_lt_one.trans hA
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hC : 0 < C := (by positivity : 0 < A/Real.pi).trans_le (le_max_left _ _)
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hq₁ : q ≤ 1/8 := min_le_left _ _
  have hq₂ : q < 1/4 := hq₁.trans_lt (by norm_num)
  have hc₁ : c ≤ 1/4 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [Real.pi_gt_three]))
  refine ⟨hc,hC,hq,hq₂,?_⟩
  filter_upwards [eventually_freeDensity_native_first_second_bounds hδ hA,
    eventually_lsy_symmetricBulkCutoff_budget hc hc₁ hq (hq₂.le.trans (by norm_num))] with n hNative hBudget
  intro hn u G g t₀ hG hG₁ hg hReg hT₀ hT₁ hDiag ht₀ i₀ hi₀ hCenter
  intro hNE F p X Y r
  let _ : Nonempty (Fin n) := hNE
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hr : 0 < r := mul_pos hq hG
  have hrG : r < G/2 := by unfold r; linarith only [mul_lt_mul_of_pos_right hq₂ hG,hG]
  have hF : Continuous F := (continuous_freeBranchCDF (eigenvalue u) ht₀).comp Complex.continuous_ofReal
  have hMF : Monotone F := monotone_freeBranchCDF (eigenvalue u) ht₀
  have hF0 : F 0 = ((i₀ : ℝ)+p)/N := by
    have h := freeBranchCDF_freeClassicalLocation hn u ht₀ i₀
    rw [hCenter,Complex.ofReal_zero] at h
    exact h
  have hS0 : semicircleCumulativeMass 0 = ((i₀ : ℝ)+p)/N := by
    rw [semicircleCumulativeMass_zero]
    change (1 : ℝ)/2 = ((i₀.val : ℝ)+p)/N
    rw [hi₀]
    exact (central_classical_rank_eq_one_half hn).symm
  have hDF (E : ℝ) (hE : E ∈ Icc (-(G/2)) (G/2)) :
      HasDerivAt F (freeDensity u t₀ E) E ∧ freeDensity u t₀ E ∈ Icc c C := by
    have h := hNative u 0 G g t₀ hG hG₁ hg (regularAt_height_one_of_ten hReg) hT₀ hT₁ hDiag E
      (by simpa only [zero_sub,zero_add,neg_div] using hE)
    exact ⟨hasDerivAt_freeBranchCDF_real hn u ht₀ E,(min_le_left _ _).trans h.1,h.2.1.trans (le_max_left _ _)⟩
  have hDS (E : ℝ) (hE : E ∈ Icc (-(G/2)) (G/2)) :
      HasDerivAt semicircleCumulativeMass (semicircleDensity E) E ∧ semicircleDensity E ∈ Icc c C := by
    have hAbs : |E| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hE.1,hG₁],by linarith only [hE.2,hG₁]⟩
    exact ⟨hasDerivAt_semicircleCumulativeMass E,
      (min_le_right _ _).trans (semicircleDensity_lower_of_abs_le_one hAbs),
      (semicircleDensity_le_inv_pi E).trans (by rw [← one_div]; exact le_max_right _ _)⟩
  obtain ⟨hBudget,hScale⟩ := hBudget G hG hG₁ (inv_dimension_le_lsy_bulk_sq hn hδ.le hg hT₀ hT₁)
  have hSym : semicircleCumulativeMass (-r) = 2*semicircleCumulativeMass 0-semicircleCumulativeMass r := by
    rw [semicircleCumulativeMass_neg,semicircleCumulativeMass_zero]
    ring
  obtain ⟨k,hK,hKadm,hMax,hSize,hRanks,hL₀,hR₀,hL₁,hR₁⟩ :=
    exists_maximal_symmetricBulkCutoff hF continuous_semicircleCumulativeMass hMF monotone_semicircleCumulativeMass
      hN hr hrG hc hC hF0 hS0 hSym hDF hDS hBudget hScale
  have hk : 0 < (k : ℝ) := (by positivity : 0 < c*N*r/4).trans_le hSize
  obtain ⟨lo,hi,hLH,hL,hH⟩ := exists_symmetric_rank_endpoints hn (Nat.cast_pos.mp hk) hK
  have hL' : (lo : ℝ) = (i₀ : ℝ)-(k : ℝ) := by rwa [show (i₀ : ℝ) = (((n-1)/2 : ℕ) : ℝ) by exact_mod_cast hi₀]
  have hH' : (hi : ℝ) = (i₀ : ℝ)+(k : ℝ) := by rwa [show (i₀ : ℝ) = (((n-1)/2 : ℕ) : ℝ) by exact_mod_cast hi₀]
  have hlo : lo ≤ i₀ := by
    change lo.val ≤ i₀.val
    exact_mod_cast (show (lo : ℝ) ≤ (i₀ : ℝ) by rw [hL']; linarith only [hk])
  have hhi : i₀ ≤ hi := by
    change i₀.val ≤ hi.val
    exact_mod_cast (show (i₀ : ℝ) ≤ (hi : ℝ) by rw [hH']; linarith only [hk])
  have hKupper : (k : ℝ) ≤ N*C*r := symmetricBulkCutoffAdmissible_rank_le hN hr.le hF0
    (fun E hE => let h := hDF E ⟨(neg_nonpos.mpr (half_pos hG).le).trans hE.1,hE.2.trans hrG.le⟩
                 ⟨h.1,h.2.2⟩) hKadm
  have hKsmall : (k : ℝ) < N*(c*(G/4)) := by
    apply hKupper.trans_lt
    have hQ : q*(8*C) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right (1/8) (c/(8*C)))
    have hB := mul_le_mul_of_nonneg_right hQ (mul_nonneg hN.le hG.le)
    unfold r
    nlinarith only [hB,show 0 < N*c*G by positivity]
  refine ⟨k,lo,hi,hLH,hlo,hhi,hL',hH',hKadm,hMax,hSize,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hL',hH'] at hx
    exact ⟨by linarith only [hx.1,hKsmall],by linarith only [hx.2,hKsmall]⟩
  · rwa [hL',hH']
  · rwa [hL']
  · rwa [hH']
  · rwa [hL']
  · rwa [hH']

end LevyProbe
