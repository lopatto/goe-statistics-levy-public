module

public import Gaussian.ScalarEquation
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The characteristic map on the closed finite-empirical subordination branch. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology ComplexConjugate

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `mgi`: a scalar inverse denominator of the initial empirical measure. -/
def inversePole (v : ι → ℝ) (w : ℂ) (j : ι) : ℂ := ((v j : ℂ) - w)⁻¹

/-- `mgi`: the scaled inverse-square mass of the initial empirical measure. -/
def characteristicMass (v : ι → ℝ) (s : ℝ) (w : ℂ) : ℝ :=
  s / (Fintype.card ι : ℝ) * ∑ i, Complex.normSq (inversePole v w i)

/-- `mgi`: the finite characteristic map, written in the manuscript's sign. -/
def characteristic (v : ι → ℝ) (s : ℝ) (w : ℂ) : ℂ :=
  w - (s : ℂ) * stieltjesVector v w

/-- `mgi`: a closed set excluding every pole by the subordination mass bound. -/
def separatedFromPoles (v : ι → ℝ) (s : ℝ) : Set ℂ :=
  {w | ∀ i, s / (Fintype.card ι : ℝ) ≤ Complex.normSq ((v i : ℂ) - w)}

/-- `mgi`: the closed characteristic branch used to take the upper boundary limit. -/
def closedCharacteristicDomain (v : ι → ℝ) (s : ℝ) : Set ℂ :=
  ({w | 0 ≤ w.im} ∩ separatedFromPoles v s) ∩
    {w | characteristicMass v s w ≤ 1}

private lemma card_pos_real [Nonempty ι] : 0 < (Fintype.card ι : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

private lemma pole_ne_zero [Nonempty ι] {v : ι → ℝ} {s : ℝ} (hs : 0 < s)
    {w : ℂ} (hw : w ∈ separatedFromPoles v s) (i : ι) : (v i : ℂ) - w ≠ 0 :=
  Complex.normSq_pos.mp ((div_pos hs (card_pos_real (ι := ι))).trans_le (hw i))

/-- `mgi`: the imaginary equation expresses the characteristic height via its mass. -/
theorem characteristic_im (v : ι → ℝ) (s : ℝ) (w : ℂ) :
    (characteristic v s w).im = w.im * (1 - characteristicMass v s w) := by
  rw [characteristic, Complex.sub_im, Complex.im_ofReal_mul, stieltjesVector_im,
    characteristicMass]
  simp only [inversePole, map_inv₀]
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  ring

/-- `mgi`: at positive height the positive solution lies in the closed branch. -/
theorem mem_closedCharacteristicDomain_of_upper [Nonempty ι] {v : ι → ℝ} {s : ℝ}
    (hs : 0 < s) {w : ℂ} (hwi : 0 < w.im) (hF : 0 < (characteristic v s w).im) :
    w ∈ closedCharacteristicDomain v s := by
  rw [characteristic_im] at hF
  have hmass : characteristicMass v s w < 1 := by
    have ht := pos_of_mul_pos_right hF hwi.le
    linarith
  refine ⟨⟨hwi.le, ?_⟩, hmass.le⟩
  intro i
  have hi : 0 < Complex.normSq ((v i : ℂ) - w) := by
    apply Complex.normSq_pos.mpr
    intro heq
    have he := congrArg Complex.im heq
    simp [hwi.ne'] at he
  have hscale : 0 ≤ s / (Fintype.card ι : ℝ) := div_nonneg hs.le (card_pos_real (ι := ι)).le
  have hterm : (s / (Fintype.card ι : ℝ)) * Complex.normSq (inversePole v w i) ≤
      characteristicMass v s w :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (inversePole v w j))
        (Finset.mem_univ i)) hscale
  have hstep := hterm.trans hmass.le
  rw [inversePole, map_inv₀, ← div_eq_mul_inv] at hstep
  exact (div_le_iff₀ hi).mp hstep |>.trans_eq (one_mul _)

private theorem poleRegion_isClosed (v : ι → ℝ) (s : ℝ) :
    IsClosed (separatedFromPoles v s) := by
  rw [show separatedFromPoles v s =
      ⋂ i, {w : ℂ | s / (Fintype.card ι : ℝ) ≤ Complex.normSq ((v i : ℂ) - w)} by
    ext w
    simp [separatedFromPoles]]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (Complex.continuous_normSq.comp (continuous_const.sub continuous_id))

private theorem continuousOn_inversePole [Nonempty ι] (v : ι → ℝ) (i : ι)
    {s : ℝ} (hs : 0 < s) : ContinuousOn (fun w => inversePole v w i) (separatedFromPoles v s) :=
  (continuous_const.sub continuous_id).continuousOn.inv₀ fun _ hw => pole_ne_zero hs hw i

/-- `mgi`: there are no poles of the finite transform on the separated region. -/
theorem continuousOn_stieltjesVector [Nonempty ι] (v : ι → ℝ)
    {s : ℝ} (hs : 0 < s) : ContinuousOn (stieltjesVector v) (separatedFromPoles v s) := by
  unfold stieltjesVector
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_inversePole v i hs)

private theorem continuousOn_characteristicMass [Nonempty ι] (v : ι → ℝ)
    {s : ℝ} (hs : 0 < s) : ContinuousOn (characteristicMass v s) (separatedFromPoles v s) :=
  continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp_continuousOn (continuousOn_inversePole v i hs))

/-- `mgi`: the positive-height branch has a closed, pole-free boundary domain. -/
theorem isClosed_closedCharacteristicDomain [Nonempty ι] (v : ι → ℝ)
    {s : ℝ} (hs : 0 < s) : IsClosed (closedCharacteristicDomain v s) := by
  rw [closedCharacteristicDomain, Set.inter_assoc]
  have hpre := (continuousOn_characteristicMass v hs).preimage_isClosed_of_isClosed
    (poleRegion_isClosed v s) (isClosed_Iic (a := (1 : ℝ)))
  exact (isClosed_le continuous_const Complex.continuous_im).inter hpre

/-- `mgi`: the characteristic map is continuous on its closed branch. -/
theorem continuousOn_characteristic [Nonempty ι] (v : ι → ℝ)
    {s : ℝ} (hs : 0 < s) : ContinuousOn (characteristic v s) (closedCharacteristicDomain v s) := by
  unfold characteristic
  exact continuousOn_id.sub
    (continuousOn_const.mul ((continuousOn_stieltjesVector v hs).mono fun _ hw => hw.1.2))

/-- `mgi`: characteristic points in the closed branch map into the closed upper half-plane. -/
theorem characteristic_im_nonneg {v : ι → ℝ} {s : ℝ} {w : ℂ}
    (hw : w ∈ closedCharacteristicDomain v s) : 0 ≤ (characteristic v s w).im := by
  rw [characteristic_im]
  exact mul_nonneg hw.1.1 (sub_nonneg.mpr hw.2)

private lemma stieltjesVector_norm_sq_le [Nonempty ι] (v : ι → ℝ) (w : ℂ) :
    ‖stieltjesVector v w‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, Complex.normSq (inversePole v w i) := by
  classical
  let a (i : ι) := inversePole v w i
  have htriangle : ‖∑ i, a i‖ ^ 2 ≤ (∑ i, ‖a i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Complex.sq_norm] at hCS
  have hnorm :
      ‖stieltjesVector v w‖ ^ 2 =
        ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ‖∑ i, a i‖ ^ 2 := by
    simp [stieltjesVector, a, inversePole, norm_inv, mul_pow]
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left (htriangle.trans hCS) (sq_nonneg _)).trans_eq ?_
  field_simp [(card_pos_real (ι := ι)).ne']
  rfl

/-- `universalityperturbation3`: the characteristic displaces its argument by at most
the square root of the variance time. This includes the real boundary branch. -/
theorem norm_sub_characteristic_le_sqrt [Nonempty ι] {v : ι → ℝ} {s : ℝ}
    (hs : 0 < s) {w : ℂ} (hw : w ∈ closedCharacteristicDomain v s) :
    ‖w - characteristic v s w‖ ≤ Real.sqrt s := by
  rw [characteristic, sub_sub_cancel, norm_mul, Complex.norm_of_nonneg hs.le]
  apply (Real.le_sqrt (by positivity) hs.le).mpr
  rw [mul_pow]
  calc
    s ^ 2 * ‖stieltjesVector v w‖ ^ 2 ≤
        s ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, Complex.normSq (inversePole v w i)) :=
      mul_le_mul_of_nonneg_left (stieltjesVector_norm_sq_le v w) (sq_nonneg s)
    _ = s * characteristicMass v s w := by simp only [characteristicMass, div_eq_mul_inv]; ring
    _ ≤ s := (mul_le_mul_of_nonneg_left hw.2 hs.le).trans_eq (mul_one _)

private lemma stieltjesVector_sub {v : ι → ℝ} {s : ℝ} [Nonempty ι]
    (hs : 0 < s) {w w' : ℂ} (hw : w ∈ separatedFromPoles v s)
    (hw' : w' ∈ separatedFromPoles v s) :
    stieltjesVector v w - stieltjesVector v w' =
      (w - w') * ((Fintype.card ι : ℂ)⁻¹ *
        ∑ i, inversePole v w i * inversePole v w' i) := by
  unfold stieltjesVector
  rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [inversePole]
  field_simp [pole_ne_zero hs hw i, pole_ne_zero hs hw' i]
  ring

private lemma normSq_sub_conj (a b : ℂ) :
    Complex.normSq (a - conj b) =
      Complex.normSq a + Complex.normSq b - 2 * (a*b).re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.mul_re]
  ring

/-- `mgi`: continuity at real energies rests on injectivity on the closed branch. -/
theorem characteristic_injOn [Nonempty ι] (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    InjOn (characteristic v s) (closedCharacteristicDomain v s) := by
  intro w hw w' hw' h
  by_contra hne
  let a := inversePole v w
  let b := inversePole v w'
  have hdiff := stieltjesVector_sub hs hw.1.2 hw'.1.2
  have hchar : w - w' = (s : ℂ) * (stieltjesVector v w - stieltjesVector v w') := by
    unfold characteristic at h
    linear_combination h
  rw [hdiff] at hchar
  have hfactor : (w - w') *
      (1 - (s : ℂ) * (Fintype.card ι : ℂ)⁻¹ * (∑ i, a i * b i)) = 0 := by
    calc
      _ = (w - w') - (s : ℂ) * ((w - w') *
            ((Fintype.card ι : ℂ)⁻¹ * (∑ i, a i * b i))) := by ring
      _ = 0 := sub_eq_zero.mpr hchar
  have hproduct := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne))
  have hcasting : (s : ℂ) * (Fintype.card ι : ℂ)⁻¹ = ((s / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
  rw [hcasting] at hproduct
  have hreal := congrArg Complex.re hproduct
  simp only [Complex.one_re, Complex.re_ofReal_mul, Complex.re_sum] at hreal
  have hsum :
      s / (Fintype.card ι : ℝ) * (∑ i, Complex.normSq (a i - conj (b i))) =
        characteristicMass v s w + characteristicMass v s w' - 2 := by
    simp only [normSq_sub_conj, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ = (s / (Fintype.card ι : ℝ) * ∑ i, Complex.normSq (a i)) +
      (s / (Fintype.card ι : ℝ) * ∑ i, Complex.normSq (b i)) - 2
    rw [mul_sub, mul_add]
    linear_combination -2 * hreal.symm
  have hscale := div_pos hs (card_pos_real (ι := ι))
  have hsum_nonneg : 0 ≤ ∑ i, Complex.normSq (a i - conj (b i)) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hzero : ∑ i, Complex.normSq (a i - conj (b i)) = 0 := by
    by_contra hnonzero
    have hp := mul_pos hscale (lt_of_le_of_ne hsum_nonneg (Ne.symm hnonzero))
    have hw₁ : characteristicMass v s w ≤ 1 := hw.2
    have hw₂ : characteristicMass v s w' ≤ 1 := hw'.2
    rw [hsum] at hp
    linarith
  let i : ι := Classical.choice inferInstance
  have hi : Complex.normSq (a i - conj (b i)) ≤ ∑ j, Complex.normSq (a j - conj (b j)) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (a j - conj (b j))) (Finset.mem_univ i)
  rw [hzero] at hi
  have hab := sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    (le_antisymm hi (Complex.normSq_nonneg _)))
  have hdenom : (v i : ℂ) - w = (v i : ℂ) - conj w' := by
    apply inv_injective
    simpa only [a, b, inversePole, map_inv₀, map_sub, Complex.conj_ofReal] using hab
  have hconj : w = conj w' := sub_right_inj.mp hdenom
  have hre := congrArg Complex.re hconj
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_re] at hre
  simp only [Complex.conj_im] at him
  have hw₁ : 0 ≤ w.im := hw.1.1
  have hw₂ : 0 ≤ w'.im := hw'.1.1
  exact hne (Complex.ext hre (by linarith))

end LevyProbe
