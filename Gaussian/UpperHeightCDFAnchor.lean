module

public import Gaussian.SpectralCDFComparison
import Gaussian.SubordinatePoint

/-! A quantitative large-height reference for the two cumulative functions. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- A bounded finite spectrum gives a quantitative approach to the common
Cauchy smoothing value one half at very large height. -/
theorem abs_cauchySpectralCDF_sub_half_le {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℝ) (E : ℝ) {Y R : ℝ} (hY : 0 < Y)
    (hR : ∀ i, |v i-E| ≤ R) :
    |cauchySpectralCDF v E Y-1/2| ≤ R/(Real.pi*Y) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let T := ∑ i, Real.arctan ((v i-E)/Y)
  have heq : cauchySpectralCDF v E Y - 1/2 = -T/(Real.pi*(n : ℝ)) := by
    unfold cauchySpectralCDF cauchyHalfLine
    rw [Finset.sum_sub_distrib,
      ← Finset.sum_div Finset.univ (fun i : Fin n => Real.arctan ((v i-E)/Y)) Real.pi,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change ((n : ℝ)*(1/2)-T/Real.pi)/(n : ℝ)-1/2 = -T/(Real.pi*(n : ℝ))
    field_simp [hN.ne',Real.pi_pos.ne']
    <;> ring
  rw [heq,abs_div,abs_neg,abs_of_pos (mul_pos Real.pi_pos hN)]
  have hT := norm_sum_le (Finset.univ : Finset (Fin n)) (fun i => Real.arctan ((v i-E)/Y))
  calc
    _ ≤ (∑ i, |Real.arctan ((v i-E)/Y)|)/(Real.pi*(n : ℝ)) :=
      div_le_div_of_nonneg_right (by simpa only [T,Real.norm_eq_abs] using hT) (by positivity)
    _ ≤ (∑ _i : Fin n, R/Y)/(Real.pi*(n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      refine Real.abs_arctan_le_abs.trans ?_
      rw [abs_div,abs_of_pos hY]
      exact div_le_div_of_nonneg_right (hR i) hY.le
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp [hN.ne',hY.ne',Real.pi_pos.ne']

private theorem pi_div_two_sub_arg_eq_arctan {z : ℂ} (hz : 0 < z.im) :
    Real.pi/2-z.arg = Real.arctan (z.re/z.im) := by
  have hArgUpper := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have hArgLower : 0 < z.arg := by
    apply lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
    intro h
    exact hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  have h := Real.arctan_tan (x := Real.pi/2-z.arg) (by linarith) (by linarith)
  rwa [Real.tan_pi_div_two_sub,Complex.tan_arg,inv_div,eq_comm] at h

/-- The physical free cumulative function has the same large-height
reference one half, with an explicit characteristic displacement error. -/
theorem abs_freeBranchCDF_sub_half_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) {Y R : ℝ} (hY : 0 < Y)
    (hR : ∀ i, |eigenvalue u i-E| ≤ R) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    |freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(Y : ℂ)*Complex.I)-1/2| ≤
      (R+Real.sqrt s)/(Real.pi*Y) + s/(2*Real.pi*Y^2) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let v := eigenvalue u
  let z := (E : ℂ)+(Y : ℂ)*Complex.I
  let w := freeBranchPoint v hs z
  let m := stieltjesVector v w
  let f := fun i : Fin n => Real.pi/2-(w-(v i : ℂ)).arg
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz : z.im = Y := by simp [z,Complex.mul_im]
  have hZR : z.re = E := by simp [z,Complex.mul_re]
  have hmeq : m = freeStieltjes u s E Y :=
    stieltjesVector_freeBranchPoint_eq_freeStieltjes hn u hs hY
  have hm : ‖m‖ ≤ Y⁻¹ := hmeq ▸ freeStieltjes_norm_le_inv_height hn u hs.le hY
  have hMpos : 0 ≤ m.im := hmeq ▸ (freeStieltjes_isSubordination hn u hs.le hY).1.le
  have hwEq := congrArg Complex.im (characteristic_freeBranchPoint v hs (hz ▸ hY.le))
  rw [characteristic,Complex.sub_im,Complex.im_ofReal_mul,hz] at hwEq
  have hwi : Y ≤ w.im := by
    change w.im-s*m.im = Y at hwEq
    linarith only [hwEq,mul_nonneg hs.le hMpos]
  have hshift := Complex.abs_re_le_norm (w-z)
  rw [Complex.sub_re,hZR] at hshift
  have hShift : |w.re-E| ≤ Real.sqrt s :=
    hshift.trans (norm_freeBranchPoint_sub_le_sqrt v hs (hz ▸ hY.le))
  have hPhase (i : Fin n) : |f i| ≤ (R+Real.sqrt s)/Y := by
    have hPos : 0 < (w-(v i : ℂ)).im := by
      rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact hY.trans_le hwi
    unfold f
    rw [pi_div_two_sub_arg_eq_arctan hPos]
    refine Real.abs_arctan_le_abs.trans ?_
    rw [abs_div,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero,
      abs_of_pos (hY.trans_le hwi)]
    have hTri := abs_sub_le w.re E (v i)
    rw [abs_sub_comm E (v i)] at hTri
    have hb := hTri.trans (add_le_add hShift (hR i))
    have hb' := hb.trans_eq (add_comm _ _)
    refine (div_le_div_of_nonneg_right hb' (hY.trans_le hwi).le).trans ?_
    exact div_le_div_of_nonneg_left ((abs_nonneg _).trans hb') hY hwi
  have hArg : |(n : ℝ)⁻¹*(∑ i, f i)| ≤ (R+Real.sqrt s)/Y := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le)]
    have hsum : |∑ i, f i| ≤ (n : ℝ)*((R+Real.sqrt s)/Y) := by
      calc
        _ ≤ ∑ i, |f i| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ f
        _ ≤ ∑ _i : Fin n, (R+Real.sqrt s)/Y := Finset.sum_le_sum fun i _ => hPhase i
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)).trans_eq
      (by rw [← mul_assoc,inv_mul_cancel₀ hN.ne',one_mul])
  have hSq : |(m^2).im| ≤ Y⁻¹^2 := by
    exact (Complex.abs_im_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hm 2)
  have hEq : freeBranchCDF v hs z-1/2 =
      ((n : ℝ)⁻¹*(∑ i, f i)-(s/2)*(m^2).im)/Real.pi := by
    unfold freeBranchCDF
    rw [freeLogPotential_im_eq_sum_arg,Fintype.card_fin]
    change 1-((n : ℝ)⁻¹*(∑ i, (w-(v i : ℂ)).arg)+(s/2)*(m^2).im)/Real.pi-1/2 = _
    unfold f
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hN.ne',Real.pi_pos.ne']
    <;> ring
  change |freeBranchCDF v hs z-1/2| ≤ _
  rw [hEq,abs_div,abs_of_pos Real.pi_pos]
  refine (div_le_div_of_nonneg_right (abs_sub_le _ 0 _) Real.pi_pos.le).trans ?_
  rw [sub_zero,zero_sub,abs_neg,abs_mul (s/2),abs_of_nonneg (by positivity : 0 ≤ s/2)]
  refine (div_le_div_of_nonneg_right
    (add_le_add hArg (mul_le_mul_of_nonneg_left hSq (by positivity))) Real.pi_pos.le).trans_eq ?_
  ring

/-- A vertical trace bound from `H` to `Y`, plus the deterministic
large-height reference, provides the upper endpoint for cumulative comparison. -/
theorem abs_cauchySpectralCDF_sub_freeBranchCDF_le_upperAnchor
    {n : ℕ} (hn : 0 < n) (u x : UpperEntries n) {s : ℝ} (hs : 0 < s)
    (E : ℝ) {H Y B Ru Rx : ℝ} (hH : 0 < H) (hHY : H ≤ Y)
    (htrace : ∀ t ∈ Icc H Y, ‖traceResolvent x E t-freeStieltjes u s E t‖ ≤ B/t)
    (hu : ∀ i, |eigenvalue u i-E| ≤ Ru) (hx : ∀ i, |eigenvalue x i-E| ≤ Rx) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    |cauchySpectralCDF (eigenvalue x) E H -
      freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(H : ℂ)*Complex.I)| ≤
      (B/Real.pi)*Real.log (Y/H) + (Rx+Ru+Real.sqrt s)/(Real.pi*Y) +
        s/(2*Real.pi*Y^2) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let d := fun t : ℝ => cauchySpectralCDF (eigenvalue x) E t -
    freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(t : ℂ)*Complex.I)
  have hY : 0 < Y := hH.trans_le hHY
  have h := abs_sub_cauchySpectralCDF_sub_freeBranchCDF_le_log hn u x hs E hH hHY htrace
  change |d Y-d H| ≤ _ at h
  have hsmooth := abs_cauchySpectralCDF_sub_half_le hn (eigenvalue x) E hY hx
  have hfree := abs_freeBranchCDF_sub_half_le hn u hs E hY hu
  have htop := abs_sub_le (cauchySpectralCDF (eigenvalue x) E Y) (1/2)
    (freeBranchCDF (eigenvalue u) hs ((E : ℂ)+(Y : ℂ)*Complex.I))
  rw [abs_sub_comm (1/2)] at htop
  have h₁ : |d Y| ≤ (Rx+Ru+Real.sqrt s)/(Real.pi*Y)+s/(2*Real.pi*Y^2) := by
    change |d Y| ≤ _ at htop ⊢
    refine htop.trans ((add_le_add hsmooth hfree).trans_eq ?_)
    ring
  have h₂ := abs_sub_le (d Y) 0 (d Y-d H)
  simp only [sub_zero,zero_sub,abs_neg,show d Y-(d Y-d H)=d H by ring] at h₂
  change |d H| ≤ _
  linarith only [h₁,h₂,h]

end LevyProbe
