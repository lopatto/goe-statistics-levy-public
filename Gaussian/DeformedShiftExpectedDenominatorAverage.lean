module

public import Gaussian.DeformedShiftReferenceWard
public import Gaussian.ShiftReciprocalAverage

/-! The exact stable averaged denominator coefficient of LSY v4 (6.75)–(6.76). -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace LevyProbe

/-- The diagonal list and the eigenvalue list have the same Stieltjes
transform, so differentiation shows that their squared poles agree. -/
theorem deformedShiftSubordinatePoleSquareMean_eq_reference
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) :
    let r (j : Fin n) := z-(symmetricFill u j j : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z
    deformedShiftSubordinatePoleSquareMean u t z = (n : ℂ)⁻¹*∑ j, ((r j)⁻¹)^2 := by
  intro r
  let w := deformedShiftSubordinatePoint u t z
  let d := fun j => symmetricFill u j j
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hw : w.im ≠ 0 := deformedShiftSubordinatePoint_im_ne_zero hn u ht hz
  have hUpper (q : ℂ) (hq : 0 < q.im) : stieltjesVector (eigenvalue u) q = stieltjesVector d q := by
    have h := traceResolvent_eq_stieltjesVector u q.re q.im
    rw [Complex.re_add_im] at h
    exact h.symm.trans (traceResolvent_eq_diagonalStieltjesVector u hu hq)
  have hConj (a : Fin n → ℝ) (q : ℂ) : stieltjesVector a (conj q) = conj (stieltjesVector a q) := by
    simp only [stieltjesVector,map_mul,map_inv₀,map_natCast,map_sum,map_sub,Complex.conj_ofReal]
  have hAt : stieltjesVector (eigenvalue u) =ᶠ[𝓝 w] stieltjesVector d := by
    have hOpen : IsOpen {q : ℂ | q.im ≠ 0} :=
      (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
    filter_upwards [hOpen.mem_nhds hw] with q hq
    rcases lt_or_gt_of_ne hq with h | h
    · have hc : 0 < (conj q).im := by simpa only [Complex.conj_im,neg_pos] using h
      have he := hUpper (conj q) hc
      rw [hConj,hConj] at he
      simpa only [Complex.conj_conj] using congrArg (fun v : ℂ => conj v) he
    · exact hUpper q h
  have h := hasDerivAt_finiteStieltjes_of_ne (eigenvalue u) hw
  have h' := hasDerivAt_finiteStieltjes_of_ne d hw
  have hEq := (h.congr_of_eventuallyEq hAt.symm).unique h'
  have hP (j : Fin n) : (r j)⁻¹ = -inversePole d w j := by
    have h : r j = -((d j : ℂ)-w) := by unfold r d w deformedShiftSubordinatePoint; ring
    rw [h,inv_neg]
    rfl
  simp_rw [hP,even_two.neg_pow]
  simpa only [Fintype.card_fin,deformedShiftSubordinatePoleSquareMean,deformedShiftSubordinatePole,w] using hEq

/-- The native minor law compares the site-averaged ensemble denominator
coefficient to the physical stability coefficient while preserving the
bounded quadratic average needed for the T1 estimates. -/
theorem deformedShift_expectedDenominator_average_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.im ≠ 0)
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hFree : c ≤ |(deformedFreeStieltjesComplex u t z).im|)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ y ∈ G, ∀ j : Fin n,
      ‖normalizedMinorResolventTrace y j z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a (j : Fin n) := ∫ w, deformedShiftSchurDenominator w j z.re z.im ∂μ
    let q := K/((n : ℝ)*|z.im|)+2/|z.im| * μ.real Gᶜ
    q ≤ c/2 →
      (t/(n : ℝ))*(∑ j, ‖(a j)⁻¹‖^2) ≤ 4 ∧
      ‖((t/(n : ℝ) : ℝ) : ℂ)*(∑ j, ((a j)⁻¹)^2) -
        (t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z‖ ≤ 6*(q/c) := by
  intro μ a q hq
  let m := deformedFreeStieltjesComplex u t z
  let b (j : Fin n) := z-(symmetricFill u j j : ℂ)+(t : ℂ)*m
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq₀ : 0 ≤ q := by dsimp only [q]; positivity
  have hL (j : Fin n) : |z.im|+t*c ≤ ‖b j‖ := by
    have h := Complex.abs_im_le_norm (b j)
    change |(z-(symmetricFill u j j : ℂ)+(t : ℂ)*deformedFreeStieltjesComplex u t z).im| ≤ _ at h
    rw [abs_im_deformedShift_referenceDenominator hn u j ht.le hz] at h
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFree ht.le)).trans h
  have hB (j : Fin n) : b j ≠ 0 :=
    norm_pos_iff.mp ((add_pos (abs_pos.mpr hz) (mul_pos ht hc)).trans_le (hL j))
  have hClose (j : Fin n) : ‖a j-b j‖ ≤ (q/c)*‖b j‖ := by
    refine (norm_integral_deformedShiftSchurDenominator_sub_freeStieltjes_le u hu j ht.le hz hK hG
      (fun w hw => hLocal w hw j)).trans ?_
    change t*q ≤ (q/c)*‖b j‖
    calc
      _ = (q/c)*(t*c) := by field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans (hL j))
        (div_nonneg hq₀ hc.le)
  have h := weighted_inv_sq_sum_and_sub_le_of_relative_close hB (div_nonneg hq₀ hc.le)
    ((div_le_iff₀ hc).2 (hq.trans_eq (by ring))) (div_nonneg ht.le hN.le) hClose
    (deformedShift_referenceDenominator_ward_le_one hn u hu ht.le hz)
  refine ⟨h.1,?_⟩
  have he : (t : ℂ)*deformedShiftSubordinatePoleSquareMean u t z =
      ((t/(n : ℝ) : ℝ) : ℂ)*(∑ j, ((b j)⁻¹)^2) := by
    rw [deformedShiftSubordinatePoleSquareMean_eq_reference hn u hu ht.le hz,
      Complex.ofReal_div,Complex.ofReal_natCast]
    change (t : ℂ)*((n : ℂ)⁻¹*∑ j, ((b j)⁻¹)^2) = _
    rw [div_eq_mul_inv,mul_assoc]
  rw [he]
  exact h.2

end LevyProbe
