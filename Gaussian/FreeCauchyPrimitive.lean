module

public import Gaussian.Boundary
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! An exact analytic primitive of the physical free convolution transform. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private def closedUpperProjection (z : ℂ) : ClosedUpperHalfPlane :=
  ⟨(z.re : ℂ) + ((max z.im 0 : ℝ) : ℂ)*Complex.I,
    by simp [ClosedUpperHalfPlane, Complex.mul_im]⟩

private theorem coe_closedUpperProjection {z : ℂ} (hz : 0 ≤ z.im) :
    (closedUpperProjection z : ℂ) = z := by
  apply Complex.ext <;> simp [closedUpperProjection, Complex.mul_re, Complex.mul_im, max_eq_left hz]

private theorem continuous_closedUpperProjection : Continuous closedUpperProjection := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.max continuous_const)).mul continuous_const)

/-- The inverse physical characteristic, continuously extended to all arguments
by projecting onto the closed upper half-plane. -/
@[no_expose] def freeBranchPoint (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) : ℂ :=
  ((characteristicHomeomorph v hs).symm (closedUpperProjection z) :
    closedCharacteristicDomain v s).val

theorem freeBranchPoint_mem (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    freeBranchPoint v hs z ∈ closedCharacteristicDomain v s :=
  ((characteristicHomeomorph v hs).symm (closedUpperProjection z)).property

theorem continuous_freeBranchPoint (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (freeBranchPoint v hs) :=
  continuous_subtype_val.comp
    ((characteristicHomeomorph v hs).symm.continuous.comp continuous_closedUpperProjection)

theorem characteristic_freeBranchPoint (v : ι → ℝ) {s : ℝ} (hs : 0 < s)
    {z : ℂ} (hz : 0 ≤ z.im) :
    characteristic v s (freeBranchPoint v hs z) = z := by
  unfold freeBranchPoint
  rw [← characteristicHomeomorph_apply v hs, Homeomorph.apply_symm_apply,
    coe_closedUpperProjection hz]

theorem freeBranchPoint_im_pos (v : ι → ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : 0 < z.im) :
    0 < (freeBranchPoint v hs z).im := by
  have h := (freeBranchPoint_mem v hs z).1.1
  have hE := congrArg Complex.im (characteristic_freeBranchPoint v hs hz.le)
  rw [characteristic_im] at hE
  by_contra! he
  change 0 ≤ (freeBranchPoint v hs z).im at h
  rw [le_antisymm he h, zero_mul] at hE
  exact hz.ne' hE.symm

theorem characteristicMass_freeBranchPoint_lt_one (v : ι → ℝ) {s : ℝ} (hs : 0 < s)
    {z : ℂ} (hz : 0 < z.im) :
    characteristicMass v s (freeBranchPoint v hs z) < 1 := by
  have hw := freeBranchPoint_im_pos v hs hz
  have h := congrArg Complex.im (characteristic_freeBranchPoint v hs hz.le)
  rw [characteristic_im] at h
  exact sub_pos.mp (pos_of_mul_pos_right (h.symm ▸ hz) hw.le)

theorem hasDerivAt_finiteStieltjes_of_ne (v : ι → ℝ) {w : ℂ}
    (hw : w.im ≠ 0) : HasDerivAt (stieltjesVector v)
      ((Fintype.card ι : ℂ)⁻¹ * ∑ i, (inversePole v w i)^2) w := by
  have hp (i : ι) : ((v i : ℂ)-w) ≠ 0 := by
    intro h
    exact hw (by simpa [Complex.sub_im] using congrArg Complex.im h)
  have hd (i : ι) : HasDerivAt (fun a : ℂ => ((v i : ℂ)-a)⁻¹)
      ((inversePole v w i)^2) w := by
    convert ((hasDerivAt_id w).const_sub (v i : ℂ)).inv (hp i) using 1
    · rfl
    · simp [inversePole, inv_pow, one_div]
  unfold stieltjesVector
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).const_mul
    (Fintype.card ι : ℂ)⁻¹

theorem hasDerivAt_finiteStieltjes (v : ι → ℝ) {w : ℂ}
    (hw : 0 < w.im) : HasDerivAt (stieltjesVector v)
      ((Fintype.card ι : ℂ)⁻¹ * ∑ i, (inversePole v w i)^2) w :=
  hasDerivAt_finiteStieltjes_of_ne v hw.ne'

private theorem norm_weighted_poleSquare_le_mass (v : ι → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (w : ℂ) :
    ‖(s : ℂ)*((Fintype.card ι : ℂ)⁻¹*∑ i, (inversePole v w i)^2)‖ ≤
      characteristicMass v s w := by
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_of_nonneg hs]
  unfold characteristicMass
  rw [div_eq_mul_inv,mul_assoc]
  refine mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)) hs
  simp only [norm_pow,Complex.sq_norm]

private theorem hasDerivAt_characteristic_positive (v : ι → ℝ) (s : ℝ) {w : ℂ}
    (hw : 0 < w.im) :
    HasDerivAt (characteristic v s)
      (1-(s : ℂ)*((Fintype.card ι : ℂ)⁻¹*∑ i, (inversePole v w i)^2)) w := by
  exact (hasDerivAt_id w).sub ((hasDerivAt_finiteStieltjes v hw).const_mul (s : ℂ))

theorem hasDerivAt_freeBranchPoint (v : ι → ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : 0 < z.im) :
    let w := freeBranchPoint v hs z
    HasDerivAt (freeBranchPoint v hs)
      (1-(s : ℂ)*((Fintype.card ι : ℂ)⁻¹*∑ i, (inversePole v w i)^2))⁻¹ z := by
  intro w
  refine HasDerivAt.of_local_left_inverse
    (continuous_freeBranchPoint v hs).continuousAt
    (hasDerivAt_characteristic_positive v s (freeBranchPoint_im_pos v hs hz)) ?_ ?_
  · have hN := (norm_weighted_poleSquare_le_mass v hs.le w).trans_lt
      (characteristicMass_freeBranchPoint_lt_one v hs hz)
    intro he
    rw [sub_eq_zero, eq_comm] at he
    rw [he, norm_one] at hN
    exact (lt_irrefl _ hN)
  · filter_upwards [((Complex.continuous_im.continuousAt (x := z)).eventually
      (lt_mem_nhds hz))] with z' hz'
    exact characteristic_freeBranchPoint v hs hz'.le

/-- Per-particle logarithmic potential at the unshifted characteristic point. -/
def freeLogPotentialAtBranch (v : ι → ℝ) (s : ℝ) (w : ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i, Complex.log (w-(v i : ℂ)) +
    (s : ℂ)*(stieltjesVector v w)^2/2

/-- The physical logarithmic primitive including the quadratic characteristic correction. -/
def freeLogPotential (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) : ℂ :=
  freeLogPotentialAtBranch v s (freeBranchPoint v hs z)

private theorem hasDerivAt_freeLogPotentialAtBranch (v : ι → ℝ) (s : ℝ) {w : ℂ}
    (hw : 0 < w.im) :
    HasDerivAt (freeLogPotentialAtBranch v s)
      (-stieltjesVector v w *
        (1-(s : ℂ)*((Fintype.card ι : ℂ)⁻¹*∑ i, (inversePole v w i)^2))) w := by
  have hlog (i : ι) : HasDerivAt (fun y : ℂ => Complex.log (y-(v i : ℂ)))
      (-inversePole v w i) w := by
    have hslit : w-(v i : ℂ) ∈ Complex.slitPlane := by
      right
      simpa [Complex.sub_im] using hw.ne'
    have h :=
      (Complex.hasDerivAt_log hslit).comp w ((hasDerivAt_id w).sub_const (v i : ℂ))
    have hflip : w-(v i : ℂ) = -((v i : ℂ)-w) := (neg_sub _ _).symm
    simpa only [Function.comp_def, id_eq, mul_one, hflip, inv_neg, inversePole] using h
  have hAvg :
      HasDerivAt (fun y : ℂ => (Fintype.card ι : ℂ)⁻¹*∑ i, Complex.log (y-(v i : ℂ)))
        (-stieltjesVector v w) w := by
    simpa only [Finset.sum_neg_distrib, mul_neg, stieltjesVector, inversePole] using
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hlog i).const_mul (Fintype.card ι : ℂ)⁻¹
  have hq := (((hasDerivAt_finiteStieltjes v hw).pow 2).const_mul (s : ℂ)).div_const 2
  unfold freeLogPotentialAtBranch
  convert hAvg.add hq using 1
  norm_num only [Nat.cast_ofNat, pow_one]
  ring

/-- The derivative of the physical logarithmic potential is exactly the
negative Stieltjes transform on the open upper half-plane. -/
theorem hasDerivAt_freeLogPotential (v : ι → ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (freeLogPotential v hs) (-stieltjesVector v (freeBranchPoint v hs z)) z := by
  let w := freeBranchPoint v hs z
  let k := (s : ℂ)*((Fintype.card ι : ℂ)⁻¹*∑ i, (inversePole v w i)^2)
  have hk : 1-k ≠ 0 := by
    have hN : ‖k‖ < 1 := (norm_weighted_poleSquare_le_mass v hs.le w).trans_lt
      (characteristicMass_freeBranchPoint_lt_one v hs hz)
    intro he
    rw [sub_eq_zero, eq_comm] at he
    rw [he, norm_one] at hN
    exact (lt_irrefl _ hN)
  have h := (hasDerivAt_freeLogPotentialAtBranch v s
    (freeBranchPoint_im_pos v hs hz)).comp z (hasDerivAt_freeBranchPoint v hs hz)
  change HasDerivAt (freeLogPotential v hs) ((-stieltjesVector v w*(1-k))*(1-k)⁻¹) z at h
  rw [mul_assoc, mul_inv_cancel₀ hk, mul_one] at h
  exact h

theorem freeBranchPoint_sub_pole_ne_zero (v : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (z : ℂ) (i : ι) : freeBranchPoint v hs z - (v i : ℂ) ≠ 0 := by
  have hsep := (freeBranchPoint_mem v hs z).1.2 i
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp := Complex.normSq_pos.mp ((div_pos hs hcard).trans_le hsep)
  exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hp))

theorem norm_freeBranchPoint_sub_le_sqrt (v : ι → ℝ) {s : ℝ} (hs : 0 < s)
    {z : ℂ} (hz : 0 ≤ z.im) : ‖freeBranchPoint v hs z-z‖ ≤ Real.sqrt s := by
  calc
    ‖freeBranchPoint v hs z-z‖ =
        ‖freeBranchPoint v hs z-characteristic v s (freeBranchPoint v hs z)‖ := by
          rw [characteristic_freeBranchPoint v hs hz]
    _ ≤ Real.sqrt s := norm_sub_characteristic_le_sqrt hs (freeBranchPoint_mem v hs z)

theorem continuous_stieltjesVector_freeBranchPoint (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (fun z => stieltjesVector v (freeBranchPoint v hs z)) :=
  (continuous_stieltjesOnClosedHalfPlane v hs).comp continuous_closedUpperProjection

theorem freeLogPotential_im_eq_sum_arg (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    let w := freeBranchPoint v hs z
    (freeLogPotential v hs z).im =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (w-(v i : ℂ)).arg +
        (s/2) * ((stieltjesVector v w)^2).im := by
  intro w
  unfold freeLogPotential freeLogPotentialAtBranch
  change ((Fintype.card ι : ℂ)⁻¹ * ∑ i, Complex.log (w-(v i : ℂ)) +
    (s : ℂ)*(stieltjesVector v w)^2/2).im = _
  rw [show (s : ℂ)*(stieltjesVector v w)^2/2 =
    ((s/2 : ℝ) : ℂ)*(stieltjesVector v w)^2 by push_cast; ring,
    Complex.add_im, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_sum]
  simp only [Complex.log_im]

/-- The imaginary logarithmic primitive extends continuously through all
real energies, including the two sides of a gap. -/
theorem continuous_freeLogPotential_im (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (fun z => (freeLogPotential v hs z).im) := by
  have harg (i : ι) : Continuous (fun z => (freeBranchPoint v hs z-(v i : ℂ)).arg) := by
    let g := fun z => freeBranchPoint v hs z-(v i : ℂ)
    have hg : Continuous g := (continuous_freeBranchPoint v hs).sub continuous_const
    have h := Real.continuous_arccos.comp
      ((Complex.continuous_re.comp hg).div hg.norm (fun z =>
        norm_ne_zero_iff.mpr (freeBranchPoint_sub_pole_ne_zero v hs z i)))
    refine h.congr fun z => ?_
    have hw : 0 ≤ (freeBranchPoint v hs z).im := (freeBranchPoint_mem v hs z).1.1
    exact (Complex.arg_of_im_nonneg_of_ne_zero
      (by simpa only [g,Complex.sub_im,Complex.ofReal_im,sub_zero] using hw)
      (freeBranchPoint_sub_pole_ne_zero v hs z i)).symm
  simp_rw [freeLogPotential_im_eq_sum_arg v hs]
  exact ((continuous_finsetSum _ (fun i _ => harg i)).const_mul _).add
    ((Complex.continuous_im.comp ((continuous_stieltjesVector_freeBranchPoint v hs).pow 2)).const_mul _)

omit [Fintype ι] [Nonempty ι] in
/-- The logarithmic primitive uses the same physical branch as `mgi`. -/
theorem stieltjesVector_freeBranchPoint_eq_freeStieltjes {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s E η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    stieltjesVector (eigenvalue x)
      (freeBranchPoint (eigenvalue x) hs ((E : ℂ)+(η : ℂ)*Complex.I)) =
      freeStieltjes x s E η := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  have hz : 0 ≤ z.im := by simpa [z,Complex.mul_im] using hη.le
  have hP : closedUpperProjection z = ⟨z, hz⟩ :=
    Subtype.ext (coe_closedUpperProjection hz)
  change stieltjesOnClosedHalfPlane (eigenvalue x) hs (closedUpperProjection z) = _
  rw [hP]
  exact stieltjesOnClosedHalfPlane_eq_freeStieltjes hn x hs hη

end LevyProbe
