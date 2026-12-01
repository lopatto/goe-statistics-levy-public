module

public import Gaussian.TimeFreeCDFTransport
public import Gaussian.EmpiricalCauchyCDF
import Mathlib.Order.Interval.Set.Infinite

/-! Free classical locations move at most twice the square root of the variance time. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace LevyProbe

private theorem tendsto_arg_real_vertical {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun η : ℝ => ((a : ℂ)+(η : ℂ)*Complex.I).arg) (𝓝[>] 0)
      (𝓝 (if 0 < a then 0 else Real.pi)) := by
  let z : ℝ → ℂ := fun η => (a : ℂ)+(η : ℂ)*Complex.I
  have hz : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hz0 : z 0 = (a : ℂ) := by simp [z]
  have ht : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (a : ℂ)) :=
    hz0 ▸ hz.continuousAt.continuousWithinAt
  by_cases hp : 0 < a
  · rw [if_pos hp]
    have hslit : (a : ℂ) ∈ Complex.slitPlane := by left; simpa using hp
    have harg : (a : ℂ).arg = 0 := Complex.arg_eq_zero_iff.mpr
      ⟨by simpa using hp.le,Complex.ofReal_im a⟩
    have hLim : Tendsto (fun η : ℝ => (z η).arg) (𝓝[>] (0 : ℝ))
        (𝓝 (a : ℂ).arg) := (Complex.continuousAt_arg hslit).tendsto.comp ht
    simpa only [harg] using hLim
  · rw [if_neg hp]
    have ha' : a < 0 := lt_of_le_of_ne (not_lt.mp hp) ha
    have haC : (a : ℂ).re < 0 := by simpa using ha'
    have hzWithin : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[{w : ℂ | 0 ≤ w.im}] (a : ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨ht, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
      simpa [z,Complex.mul_im] using (show 0 ≤ η from (mem_Ioi.mp hη).le)
    exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
      haC (Complex.ofReal_im a)).comp hzWithin

private theorem timeFreeCDF_zero_eq_arg_sum {n : ℕ} [Nonempty (Fin n)]
    (v : Fin n → ℝ) (E η : ℝ) :
    timeFreeCDF v (fun _ => (E : ℂ)+(η : ℂ)*Complex.I) 0 =
      1-((n : ℝ)⁻¹ * ∑ i, (((E-v i : ℝ) : ℂ)+(η : ℂ)*Complex.I).arg)/Real.pi := by
  unfold timeFreeCDF freeLogPotentialAtBranch
  simp only [timeFreeCharacteristic,dite_eq_right (lt_irrefl (0 : ℝ)),Complex.ofReal_zero,zero_mul,
    zero_div,add_zero,Fintype.card_fin,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.im_ofReal_mul,Complex.im_sum,Complex.log_im]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_sub]
  congr 1
  ring

/-- Away from atoms, the initial smoothed cumulative distribution converges
to the empirical half-line count. -/
theorem tendsto_timeFreeCDF_zero_empirical {n : ℕ} [Nonempty (Fin n)]
    (v : Fin n → ℝ) (E : ℝ) (hE : ∀ i, v i ≠ E) :
    Tendsto (fun η : ℝ => timeFreeCDF v (fun _ => (E : ℂ)+(η : ℂ)*Complex.I) 0)
      (𝓝[>] 0) (𝓝 (empiricalSpectralCDF v E)) := by
  classical
  let k := fun i : Fin n => if v i ≤ E then (1 : ℝ) else 0
  have hArg (i : Fin n) : Tendsto
      (fun η : ℝ => (((E-v i : ℝ) : ℂ)+(η : ℂ)*Complex.I).arg)
      (𝓝[>] 0) (𝓝 (Real.pi*(1-k i))) := by
    have h := tendsto_arg_real_vertical (sub_ne_zero.2 (hE i).symm)
    have he : (if 0 < E-v i then 0 else Real.pi) = Real.pi*(1-k i) := by
      by_cases hi : v i ≤ E
      · simp [k,hi,sub_pos.mpr (lt_of_le_of_ne hi (hE i))]
      · simp [k,hi,not_lt.mpr (sub_nonpos.mpr (le_of_not_ge hi))]
    rwa [he] at h
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hArg i)
  have h := (((hsum.const_mul (n : ℝ)⁻¹).div_const Real.pi)).const_sub (1 : ℝ)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Fintype.card_fin n ▸ Fintype.card_pos)
  have hCount : 1-((n : ℝ)⁻¹*∑ i, Real.pi*(1-k i))/Real.pi = empiricalSpectralCDF v E := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,empiricalSpectralCDF_eq_sum]
    change 1-((n : ℝ)⁻¹*(Real.pi*((n : ℝ)-∑ i, k i)))/Real.pi = (∑ i, k i)/(n : ℝ)
    field_simp [hN.ne',Real.pi_pos.ne']
    <;> ring
  rw [hCount] at h
  exact h.congr' (Eventually.of_forall fun η => (timeFreeCDF_zero_eq_arg_sum v E η).symm)

/-- The real-axis free CDF at time s brackets the initial CDF at any
energy outside the initial atoms, with displacements ±2√s. -/
theorem freeBranchCDF_displacement_barriers {n : ℕ} [Nonempty (Fin n)]
    (v : Fin n → ℝ) (E : ℝ) (hE : ∀ i, v i ≠ E) {s : ℝ} (hs : 0 < s) :
    freeBranchCDF v hs ((E-2*Real.sqrt s : ℝ) : ℂ) ≤ empiricalSpectralCDF v E ∧
    empiricalSpectralCDF v E ≤ freeBranchCDF v hs ((E+2*Real.sqrt s : ℝ) : ℂ) := by
  have hFree (A : ℝ) : Tendsto
      (fun η : ℝ => freeBranchCDF v hs ((A : ℂ)+(η : ℂ)*Complex.I))
      (𝓝[>] 0) (𝓝 (freeBranchCDF v hs (A : ℂ))) := by
    have hC : Continuous (fun η : ℝ => (A : ℂ)+(η : ℂ)*Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hL := (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hEq : (A : ℂ)+((0 : ℝ) : ℂ)*Complex.I = (A : ℂ) := by simp
    change Tendsto (fun η : ℝ => (A : ℂ)+(η : ℂ)*Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝 ((A : ℂ)+((0 : ℝ) : ℂ)*Complex.I)) at hL
    rw [hEq] at hL
    exact ((continuous_freeBranchCDF v hs).continuousAt (x := (A : ℂ))).tendsto.comp hL
  have hZero := tendsto_timeFreeCDF_zero_empirical v E hE
  refine ⟨le_of_tendsto_of_tendsto (hFree _) hZero ?_,
    le_of_tendsto_of_tendsto hZero (hFree _) ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with η hη
  · exact (timeFreeCDF_displacement_barriers v E hs hη).1
  · exact (timeFreeCDF_displacement_barriers v E hs hη).2

private theorem exists_between_avoiding_finite_spectrum {n : ℕ} (v : Fin n → ℝ)
    {a b : ℝ} (hab : a < b) : ∃ E ∈ Ioo a b, ∀ i, v i ≠ E := by
  classical
  by_contra! h
  have hRange : Ioo a b ⊆ Set.range v := by
    intro E hE
    obtain ⟨i,hi⟩ := h E hE
    exact ⟨i,hi⟩
  exact (Set.Ioo_infinite hab) ((Set.finite_range v).subset hRange)

/-- At either LSY rank offset, a free classical location stays within
2√s of the same initial ordered particle. Repeated particles are allowed. -/
theorem abs_classicalSpectralLocation_freeBranchCDF_sub_le_two_sqrt {n : ℕ}
    [Nonempty (Fin n)] {v : Fin n → ℝ} (hv : Monotone v) (i : Fin n)
    {s offset : ℝ} (hs : 0 < s) (hOffset : 0 < offset) (hOffset' : offset ≤ 1) :
    |classicalSpectralLocation (fun E : ℝ => freeBranchCDF v hs (E : ℂ))
      (((i : ℝ)+offset)/(n : ℝ))-v i| ≤ 2*Real.sqrt s := by
  let F := fun E : ℝ => freeBranchCDF v hs (E : ℂ)
  let p := ((i : ℝ)+offset)/(n : ℝ)
  let Δ := 2*Real.sqrt s
  let S := {E : ℝ | p ≤ F E}
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Fintype.card_fin n ▸ Fintype.card_pos)
  have hL : (i : ℝ)/(n : ℝ) < p := div_lt_div_of_pos_right (lt_add_of_pos_right _ hOffset) hN
  have hR : p ≤ ((i : ℝ)+1)/(n : ℝ) :=
    (classicalSpectralRank_mem_cell i offset hOffset.le hOffset').2
  have hmono : Monotone F := monotone_freeBranchCDF v hs
  have hb : v i-Δ ∈ lowerBounds S := by
    intro y hy
    by_contra! hy'
    obtain ⟨E,hE,hnot⟩ := exists_between_avoiding_finite_spectrum v
      (show y+Δ < v i by linarith only [hy'])
    have h := (freeBranchCDF_displacement_barriers v E hnot hs).1
    have hF : F y ≤ F (E-Δ) := hmono (by linarith only [hE.1])
    exact (not_le_of_gt hL) (hy.trans (hF.trans (h.trans
      (empiricalSpectralCDF_le_rank_div hv i hE.2))))
  have hUpper (y : ℝ) (hy : v i+Δ < y) : ∃ x ∈ S, x < y := by
    obtain ⟨E,hE,hnot⟩ := exists_between_avoiding_finite_spectrum v
      (show v i < y-Δ by linarith only [hy])
    have h := (freeBranchCDF_displacement_barriers v E hnot hs).2
    exact ⟨E+Δ,hR.trans ((rank_add_one_div_le_empiricalSpectralCDF hv i hE.1.le).trans h),
      by linarith only [hE.2]⟩
  have hBelow : BddBelow S := ⟨v i-Δ,hb⟩
  have hNonempty : S.Nonempty := by
    obtain ⟨x,hx,_⟩ := hUpper (v i+Δ+1) (by linarith)
    exact ⟨x,hx⟩
  have hLower : v i-Δ ≤ sInf S := le_csInf hNonempty hb
  have hUpper' : sInf S ≤ v i+Δ := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := hUpper (sInf S) h
    exact (not_lt_of_ge (csInf_le hBelow hx)) hx'
  change |sInf S-v i| ≤ Δ
  exact abs_le.mpr ⟨by linarith only [hLower],by linarith only [hUpper']⟩

end LevyProbe
