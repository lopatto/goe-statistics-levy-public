module

public import Gaussian.QuantileInputDensityBounds
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The maximal common symmetric rank interval has endpoints at the original bulk scale. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The two deformed endpoints and the positive semicircle endpoint in
LSY (A.17), written as monotone cumulative inequalities. -/
def symmetricBulkCutoffAdmissible (F S : ℝ → ℝ) (N p center r : ℝ) (k : ℕ) : Prop :=
  F (-r) ≤ (center-(k : ℝ)+p)/N ∧ (center+(k : ℝ)+p)/N ≤ F r ∧
    (center+(k : ℝ)+p)/N ≤ S r

/-- Derivative bounds give the exact increments on the energy interval. -/
theorem density_mul_sub_le_cdf_increment_le
    {F ρ : ℝ → ℝ} {lo hi c C x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hxy : x ≤ y)
    (hDer : ∀ z ∈ Icc lo hi, HasDerivAt F (ρ z) z ∧ ρ z ∈ Icc c C) :
    c*(y-x) ≤ F y-F x ∧ F y-F x ≤ C*(y-x) := by
  have hC : ContinuousOn F (Icc lo hi) := fun z hz => (hDer z hz).1.continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ F (interior (Icc lo hi)) :=
    fun z hz => (hDer z (interior_subset hz)).1.differentiableAt.differentiableWithinAt
  refine ⟨(convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv hC hDiff ?_ x hx y hy hxy,
    (convex_Icc lo hi).image_sub_le_mul_sub_of_deriv_le hC hDiff ?_ x hx y hy hxy⟩
  · intro z hz
    rw [(hDer z (interior_subset hz)).1.deriv]
    exact (hDer z (interior_subset hz)).2.1
  · intro z hz
    rw [(hDer z (interior_subset hz)).1.deriv]
    exact (hDer z (interior_subset hz)).2.2

/-- The source cutoff contains a constant multiple of `Nr` labels on each
side, and its two quantile endpoints have a fixed fraction of the input scale. -/
theorem exists_maximal_symmetricBulkCutoff
    {F S ρF ρS : ℝ → ℝ} (hF : Continuous F) (hS : Continuous S)
    (hMF : Monotone F) (hMS : Monotone S) {N p center r R c C : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hC : 0 < C)
    (hF0 : F 0 = (center+p)/N) (hS0 : S 0 = (center+p)/N)
    (hSymm : S (-r) = 2*S 0-S r)
    (hDF : ∀ e ∈ Icc (-R) R, HasDerivAt F (ρF e) e ∧ ρF e ∈ Icc c C)
    (hDS : ∀ e ∈ Icc (-R) R, HasDerivAt S (ρS e) e ∧ ρS e ∈ Icc c C)
    {K : ℕ} (hK : ⌊c*N*r/2⌋₊ ≤ K) (hScale : 4 ≤ c*N*r) :
    ∃ k ≤ K, symmetricBulkCutoffAdmissible F S N p center r k ∧
      (∀ j ≤ K, symmetricBulkCutoffAdmissible F S N p center r j → j ≤ k) ∧ c*N*r/4 ≤ (k : ℝ) ∧
      let qF := classicalSpectralLabel F N p
      let qS := classicalSpectralLabel S N p
      (∀ x ∈ Icc (center-(k : ℝ)) (center+(k : ℝ)),
        qF x ∈ Icc (-r) r ∧ F (qF x) = (x+p)/N ∧ qS x ∈ Icc (-r) r ∧ S (qS x) = (x+p)/N) ∧
      qF (center-(k : ℝ)) ≤ -(c*r/(4*C)) ∧ c*r/(4*C) ≤ qF (center+(k : ℝ)) ∧
      qS (center-(k : ℝ)) ≤ -(c*r/(4*C)) ∧ c*r/(4*C) ≤ qS (center+(k : ℝ)) := by
  classical
  let P := symmetricBulkCutoffAdmissible F S N p center r
  let m := ⌊c*N*r/2⌋₊
  let k := Nat.findGreatest P K
  have hFR (e : ℝ) (he : e ∈ Icc (-r) r) : e ∈ Icc (-R) R :=
    ⟨by linarith only [he.1,hrR],he.2.trans hrR.le⟩
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  have hL : -r ∈ Icc (-r) r := ⟨le_rfl,by linarith only [hr]⟩
  have hR : r ∈ Icc (-r) r := ⟨hL.2,le_rfl⟩
  have hFL := (density_mul_sub_le_cdf_increment_le (hFR (-r) hL) (hFR 0 h0) h0.1 hDF).1
  have hFL : c*r ≤ F 0-F (-r) := by simpa only [zero_sub,neg_neg] using hFL
  have hFU := (density_mul_sub_le_cdf_increment_le (hFR 0 h0) (hFR r hR) hr.le hDF).1
  have hFU : c*r ≤ F r-F 0 := by simpa only [sub_zero] using hFU
  have hSU := (density_mul_sub_le_cdf_increment_le (hFR 0 h0) (hFR r hR) hr.le hDS).1
  have hSU : c*r ≤ S r-S 0 := by simpa only [sub_zero] using hSU
  have hMFlo : (m : ℝ) ≤ c*N*r/2 := Nat.floor_le (by positivity)
  have hMR : (m : ℝ)/N ≤ c*r := by
    apply (div_le_iff₀ hN).2
    linarith only [hMFlo,show 0 ≤ c*N*r by positivity]
  have hP : P m := by
    change F (-r) ≤ (center-(m : ℝ)+p)/N ∧ (center+(m : ℝ)+p)/N ≤ F r ∧
      (center+(m : ℝ)+p)/N ≤ S r
    rw [show (center-(m : ℝ)+p)/N = (center+p)/N-(m : ℝ)/N by ring,
      show (center+(m : ℝ)+p)/N = (center+p)/N+(m : ℝ)/N by ring]
    exact ⟨by linarith only [hFL,hF0,hMR],by linarith only [hFU,hF0,hMR],by linarith only [hSU,hS0,hMR]⟩
  have hkP : P k := Nat.findGreatest_spec hK hP
  have hkK : k ≤ K := Nat.findGreatest_le _
  have hm : m ≤ k := Nat.le_findGreatest hK hP
  have hkm : c*N*r/4 ≤ (k : ℝ) := by
    have hFloor : c*N*r/2 < (m : ℝ)+1 := Nat.lt_floor_add_one _
    have hMCast : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
    linarith only [hFloor,hScale,hMCast]
  refine ⟨k,hkK,hkP,fun j hj hP => Nat.le_findGreatest hj hP,hkm,?_⟩
  intro qF qS
  have hk₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hQS₀ : S (-r) ≤ (center-(k : ℝ)+p)/N := by
    rw [hSymm,hS0]
    have h := hkP.2.2
    rw [show (center+(k : ℝ)+p)/N = (center+p)/N+(k : ℝ)/N by ring] at h
    rw [show (center-(k : ℝ)+p)/N = (center+p)/N-(k : ℝ)/N by ring]
    linarith only [h]
  have hQuant (T ρ : ℝ → ℝ) (hTC : Continuous T) (hTM : Monotone T)
      (hDT : ∀ e ∈ Icc (-R) R, HasDerivAt T (ρ e) e ∧ ρ e ∈ Icc c C)
      (hLower : T (-r) ≤ (center-(k : ℝ)+p)/N) (hUpper : (center+(k : ℝ)+p)/N ≤ T r) :
      ∀ x ∈ Icc (center-(k : ℝ)) (center+(k : ℝ)),
        classicalSpectralLabel T N p x ∈ Icc (-r) r ∧ T (classicalSpectralLabel T N p x) = (x+p)/N := by
    intro x hx
    have hMono : StrictMonoOn T (Ioo (-R) R) := by
      intro u hu v hv huv
      exact sub_pos.mp ((mul_pos hc (sub_pos.mpr huv)).trans_le
        (density_mul_sub_le_cdf_increment_le (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv.le hDT).1)
    have hA : T (-r) ≤ (x+p)/N := hLower.trans (div_le_div_of_nonneg_right (by linarith only [hx.1]) hN.le)
    have hB : (x+p)/N ≤ T r := (div_le_div_of_nonneg_right (by linarith only [hx.2]) hN.le).trans hUpper
    obtain ⟨e,he,hE⟩ := intermediate_value_Icc hL.2 hTC.continuousOn ⟨hA,hB⟩
    have he' : e ∈ Ioo (-R) R := ⟨by linarith only [hrR,he.1],he.2.trans_lt hrR⟩
    have hQ : classicalSpectralLabel T N p x = e := by
      unfold classicalSpectralLabel
      rw [← hE,classicalSpectralLocation_cdf_of_strictMonoOn hTM hMono he']
    rw [hQ]
    exact ⟨he,hE⟩
  have hQF := hQuant F ρF hF hMF hDF hkP.1 hkP.2.1
  have hQS := hQuant S ρS hS hMS hDS hQS₀ hkP.2.2
  have hEnds (T ρ : ℝ → ℝ) (hM : Monotone T) (hT0 : T 0 = (center+p)/N)
      (hDT : ∀ e ∈ Icc (-R) R, HasDerivAt T (ρ e) e ∧ ρ e ∈ Icc c C)
      (hQ : ∀ x ∈ Icc (center-(k : ℝ)) (center+(k : ℝ)),
        classicalSpectralLabel T N p x ∈ Icc (-r) r ∧ T (classicalSpectralLabel T N p x) = (x+p)/N) :
      classicalSpectralLabel T N p (center-(k : ℝ)) ≤ -(c*r/(4*C)) ∧
        c*r/(4*C) ≤ classicalSpectralLabel T N p (center+(k : ℝ)) := by
    let a := classicalSpectralLabel T N p (center-(k : ℝ))
    let b := classicalSpectralLabel T N p (center+(k : ℝ))
    have ha := hQ _ ⟨le_rfl,by linarith only [hk₀]⟩
    have hb := hQ _ ⟨by linarith only [hk₀],le_rfl⟩
    have hLeft : T 0-T a = (k : ℝ)/N := by rw [hT0,show T a = _ from ha.2]; ring
    have hRight : T b-T 0 = (k : ℝ)/N := by rw [hT0,show T b = _ from hb.2]; ring
    have hkPos : 0 < (k : ℝ) := (by positivity : 0 < c*N*r/4).trans_le hkm
    have ha₀ : a ≤ 0 := by
      by_contra! h
      have hn := hM h.le
      linarith only [hn,hLeft,div_pos hkPos hN]
    have hb₀ : 0 ≤ b := by
      by_contra! h
      have hn := hM h.le
      linarith only [hn,hRight,div_pos hkPos hN]
    have hA := (density_mul_sub_le_cdf_increment_le (hFR a ha.1) (hFR 0 h0) ha₀ hDT).2
    have hB := (density_mul_sub_le_cdf_increment_le (hFR 0 h0) (hFR b hb.1) hb₀ hDT).2
    rw [hLeft] at hA
    rw [hRight] at hB
    have hBnd : c*r/4 ≤ (k : ℝ)/N := (le_div_iff₀ hN).2 ((show c*r/4*N = c*N*r/4 by ring).le.trans hkm)
    have hOne : c*r/(4*C) ≤ -a := by
      rw [div_le_iff₀ (by positivity : 0 < 4*C)]
      nlinarith only [hA,hBnd]
    have hTwo : c*r/(4*C) ≤ b := by
      rw [div_le_iff₀ (by positivity : 0 < 4*C)]
      nlinarith only [hB,hBnd]
    exact ⟨by linarith only [hOne],hTwo⟩
  exact ⟨fun x hx => ⟨(hQF x hx).1,(hQF x hx).2,(hQS x hx).1,(hQS x hx).2⟩,
    (hEnds F ρF hMF hF0 hDF hQF).1,(hEnds F ρF hMF hF0 hDF hQF).2,
    (hEnds S ρS hMS hS0 hDS hQS).1,(hEnds S ρS hMS hS0 hDS hQS).2⟩

end LevyProbe
