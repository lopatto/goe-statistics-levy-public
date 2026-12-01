module

public import Gaussian.FreeCauchyPrimitive
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The free convolution cumulative distribution from its logarithmic primitive. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Cauchy-smoothed free cumulative distribution, continuously extended
at height zero by the physical branch. -/
def freeBranchCDF (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (z : ℂ) : ℝ :=
  1-(freeLogPotential v hs z).im/Real.pi

theorem continuous_freeBranchCDF (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (freeBranchCDF v hs) :=
  continuous_const.sub ((continuous_freeLogPotential_im v hs).div_const _)

theorem hasDerivAt_freeBranchCDF_energy (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    HasDerivAt (fun e : ℝ => freeBranchCDF v hs ((e : ℂ)+(η : ℂ)*Complex.I))
      ((stieltjesVector v (freeBranchPoint v hs z)).im/Real.pi) E := by
  intro z
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hpath : HasDerivAt (fun e : ℝ => (e : ℂ)+(η : ℂ)*Complex.I) (1 : ℂ) E := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt E (hasDerivAt_id E)
    exact (h.add_const ((η : ℂ)*Complex.I))
  have hm := (hasDerivAt_freeLogPotential v hs hz).comp E hpath
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt E hm
  simpa only [freeBranchCDF, Function.comp_apply, mul_one, Complex.imCLM_apply,
    Complex.neg_im, neg_div, neg_neg] using (him.div_const Real.pi).const_sub (1 : ℝ)

theorem hasDerivAt_freeBranchCDF_height (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ)
    {η : ℝ} (hη : 0 < η) :
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    HasDerivAt (fun t : ℝ => freeBranchCDF v hs ((E : ℂ)+(t : ℂ)*Complex.I))
      ((stieltjesVector v (freeBranchPoint v hs z)).re/Real.pi) η := by
  intro z
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hpath : HasDerivAt (fun t : ℝ => (E : ℂ)+(t : ℂ)*Complex.I) Complex.I η := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_id η)
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, id_eq, one_mul] using
      (h.mul_const Complex.I).const_add (E : ℂ)
  have hm := (hasDerivAt_freeLogPotential v hs hz).comp η hpath
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt η hm
  simpa only [freeBranchCDF, Function.comp_apply, Complex.imCLM_apply, Complex.mul_I_im,
    Complex.neg_re, neg_div, neg_neg] using (him.div_const Real.pi).const_sub (1 : ℝ)

private theorem continuous_add_height : Continuous
    (fun p : ℝ × ℝ => (p.2 : ℂ)+(p.1 : ℂ)*Complex.I) :=
  (Complex.continuous_ofReal.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)

/-- The boundary cumulative distribution transports the continuous
imaginary boundary values by the ordinary interval integral. -/
theorem freeBranchCDF_sub_eq_intervalIntegral (v : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (a b : ℝ) :
    freeBranchCDF v hs (b : ℂ)-freeBranchCDF v hs (a : ℂ) =
      ∫ e in a..b, (stieltjesVector v (freeBranchPoint v hs (e : ℂ))).im/Real.pi := by
  let m (η e : ℝ) := (stieltjesVector v
    (freeBranchPoint v hs ((e : ℂ)+(η : ℂ)*Complex.I))).im/Real.pi
  have hm : Continuous (Function.uncurry m) :=
    ((Complex.continuous_im.comp (continuous_stieltjesVector_freeBranchPoint v hs)).div_const _).comp
      continuous_add_height
  let F (η : ℝ) := freeBranchCDF v hs ((b : ℂ)+(η : ℂ)*Complex.I) -
    freeBranchCDF v hs ((a : ℂ)+(η : ℂ)*Complex.I)
  have hF : Continuous F := by
    unfold F
    exact ((continuous_freeBranchCDF v hs).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).sub
      ((continuous_freeBranchCDF v hs).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  let G (η : ℝ) := ∫ e in a..b, m η e
  have hG : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hm a b
  let S : Set ℝ := {η | F η = G η}
  have hS : IsClosed S := isClosed_eq hF hG
  have hEq : Ioi 0 ⊆ S := by
    intro η hη
    change F η = G η
    have hpath : Continuous (fun e : ℝ => (η,e)) := continuous_const.prodMk continuous_id
    have hmη : Continuous (m η) := show Continuous ((Function.uncurry m) ∘
      (fun e : ℝ => (η,e))) from hm.comp hpath
    have hη' : 0 < η := hη
    change _ = ∫ e in a..b, m η e
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun e : ℝ => freeBranchCDF v hs ((e : ℂ)+(η : ℂ)*Complex.I)) (f' := m η)
      (fun e _ => hasDerivAt_freeBranchCDF_energy v hs e hη') (hmη.intervalIntegrable a b)
  have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact le_rfl
  have h : F 0 = G 0 := (closure_minimal hEq hS) hzero
  simpa only [F,G,m,Complex.ofReal_zero,zero_mul,add_zero] using h

omit [Fintype ι] [Nonempty ι] in
/-- The real-axis primitive agrees with the manuscript's boundary density. -/
theorem im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity {n : ℕ}
    (hn : 0 < n) (x : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (stieltjesVector (eigenvalue x) (freeBranchPoint (eigenvalue x) hs (E : ℂ))).im/Real.pi =
      freeDensity x s E := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m (η : ℝ) := (stieltjesVector (eigenvalue x)
    (freeBranchPoint (eigenvalue x) hs ((E : ℂ)+(η : ℂ)*Complex.I))).im/Real.pi
  have hm : Continuous m :=
    ((Complex.continuous_im.comp
      (continuous_stieltjesVector_freeBranchPoint (eigenvalue x) hs)).div_const _).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hlim := (finiteEmpirical_subordinationBoundary n x s hn hs).2.2 E
  have hlim' : Tendsto m (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (freeDensity x s E)) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with η hη
    unfold m
    rw [stieltjesVector_freeBranchPoint_eq_freeStieltjes hn x hs hη]
  haveI : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  simpa only [m,Complex.ofReal_zero,zero_mul,add_zero] using
    tendsto_nhds_unique hm.continuousAt.continuousWithinAt hlim'

omit [Fintype ι] [Nonempty ι] in
/-- Between any two energies the free cumulative function increases by the
integral of the exact boundary density used in the manuscript. -/
theorem freeBranchCDF_sub_eq_integral_freeDensity {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    freeBranchCDF (eigenvalue x) hs (b : ℂ) - freeBranchCDF (eigenvalue x) hs (a : ℂ) =
      ∫ e in a..b, freeDensity x s e := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [freeBranchCDF_sub_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun e _ =>
    im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn x hs e

/-- The real-axis primitive is nondecreasing. -/
theorem monotone_freeBranchCDF (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Monotone (fun E : ℝ => freeBranchCDF v hs (E : ℂ)) := by
  intro a b hab
  apply sub_nonneg.mp
  rw [freeBranchCDF_sub_eq_intervalIntegral v hs a b]
  apply intervalIntegral.integral_nonneg hab
  intro E _
  have hIm : 0 ≤ (freeBranchPoint v hs (E : ℂ)).im :=
    (freeBranchPoint_mem v hs (E : ℂ)).1.1
  rw [stieltjesVector_im]
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => div_nonneg hIm (Complex.normSq_nonneg _))) Real.pi_pos.le

private theorem abs_re_freeBranchPoint_sub_le (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    |(freeBranchPoint v hs (E : ℂ)).re-E| ≤ Real.sqrt s := by
  have h := Complex.abs_re_le_norm (freeBranchPoint v hs (E : ℂ)-(E : ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  exact h.trans (norm_freeBranchPoint_sub_le_sqrt v hs (by simp))

/-- The physical characteristic has zero imaginary part at energies farther
than twice the square root of time from every starting particle. -/
theorem freeBranchPoint_im_eq_zero_of_far (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ)
    (hfar : ∀ i, 2*Real.sqrt s < |E-v i|) :
    (freeBranchPoint v hs (E : ℂ)).im = 0 := by
  let w := freeBranchPoint v hs (E : ℂ)
  have hdist : |w.re-E| ≤ Real.sqrt s := abs_re_freeBranchPoint_sub_le v hs E
  have hsq (i : ι) : s < Complex.normSq ((v i : ℂ)-w) := by
    have htri := abs_sub_le E w.re (v i)
    rw [abs_sub_comm E w.re] at htri
    have hd : Real.sqrt s < |w.re-v i| := by linarith only [hfar i, htri, hdist]
    have hn := Complex.abs_re_le_norm ((v i : ℂ)-w)
    rw [Complex.sub_re,Complex.ofReal_re,abs_sub_comm] at hn
    have h := pow_lt_pow_left₀ (hd.trans_le hn) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hs.le,Complex.sq_norm] at h
  have hsum :
      ∑ i, Complex.normSq (inversePole v w i) < ∑ _i : ι, s⁻¹ := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    rw [inversePole,map_inv₀]
    exact inv_strictAnti₀ hs (hsq i)
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMass : characteristicMass v s w < 1 := by
    unfold characteristicMass
    refine (mul_lt_mul_of_pos_left hsum (div_pos hs hcard)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp [hs.ne',hcard.ne']
  have hZ : (characteristic v s w).im = 0 := by
    rw [characteristic_freeBranchPoint v hs (by simp),Complex.ofReal_im]
  rw [characteristic_im] at hZ
  exact (mul_eq_zero.mp hZ).resolve_right (sub_pos.mpr hMass).ne'

private theorem stieltjesVector_im_eq_zero_of_im {v : ι → ℝ} {w : ℂ} (hw : w.im = 0) :
    (stieltjesVector v w).im = 0 := by
  rw [stieltjesVector_im]
  simp [hw]

/-- Far to the left of the start the free cumulative probability is zero. -/
theorem freeBranchCDF_eq_zero_of_far_left (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ)
    (hfar : ∀ i, E+2*Real.sqrt s < v i) :
    freeBranchCDF v hs (E : ℂ) = 0 := by
  let w := freeBranchPoint v hs (E : ℂ)
  have hdist : |w.re-E| ≤ Real.sqrt s := abs_re_freeBranchPoint_sub_le v hs E
  have hw : w.im = 0 := freeBranchPoint_im_eq_zero_of_far v hs E fun i => by
    have hi := hfar i
    rw [abs_of_neg (by linarith [Real.sqrt_nonneg s])]
    linarith
  have harg (i : ι) : (w-(v i : ℂ)).arg = Real.pi := by
    apply Complex.arg_eq_pi_iff.mpr
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero,hw,
      and_true]
    linarith [(abs_le.mp hdist).2,hfar i,Real.sqrt_nonneg s]
  have hm := stieltjesVector_im_eq_zero_of_im (v := v) hw
  have hc : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold freeBranchCDF
  rw [freeLogPotential_im_eq_sum_arg]
  change 1-((Fintype.card ι : ℝ)⁻¹*∑ i, (w-(v i : ℂ)).arg +
      (s/2)*((stieltjesVector v w)^2).im)/Real.pi = 0
  simp only [harg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two,Complex.mul_im,hm,
    mul_zero,zero_mul,add_zero]
  field_simp [hc,Real.pi_pos.ne']
  <;> ring

/-- Far to the right of the start the free cumulative probability is one. -/
theorem freeBranchCDF_eq_one_of_far_right (v : ι → ℝ) {s : ℝ} (hs : 0 < s) (E : ℝ)
    (hfar : ∀ i, v i+2*Real.sqrt s < E) :
    freeBranchCDF v hs (E : ℂ) = 1 := by
  let w := freeBranchPoint v hs (E : ℂ)
  have hdist : |w.re-E| ≤ Real.sqrt s := abs_re_freeBranchPoint_sub_le v hs E
  have hw : w.im = 0 := freeBranchPoint_im_eq_zero_of_far v hs E fun i => by
    have hi := hfar i
    rw [abs_of_pos (by linarith [Real.sqrt_nonneg s])]
    linarith
  have harg (i : ι) : (w-(v i : ℂ)).arg = 0 := by
    have hreal : ((w.re-v i : ℝ) : ℂ) = w-(v i : ℂ) := by
      apply Complex.ext
      · simp
      · simp [Complex.sub_im,hw]
    rw [← hreal]
    exact Complex.arg_ofReal_of_nonneg (by
      linarith [(abs_le.mp hdist).1,hfar i,Real.sqrt_nonneg s])
  have hm := stieltjesVector_im_eq_zero_of_im (v := v) hw
  unfold freeBranchCDF
  rw [freeLogPotential_im_eq_sum_arg]
  change 1-((Fintype.card ι : ℝ)⁻¹*∑ i, (w-(v i : ℂ)).arg +
      (s/2)*((stieltjesVector v w)^2).im)/Real.pi = 1
  simp [harg,pow_two,Complex.mul_im,hm]

omit [Fintype ι] [Nonempty ι] in
/-- The physical free cumulative distribution is the integral of the
manuscript's free density on the closed left half-line. -/
theorem freeBranchCDF_eq_integral_Iic_freeDensity {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    freeBranchCDF (eigenvalue x) hs (E : ℂ) = ∫ e in Iic E, freeDensity x s e := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨L, hL⟩ := (Set.finite_range (eigenvalue x)).bddBelow
  let a := min (E-1) (L-2*Real.sqrt s-1)
  have ha : a ≤ E := (min_le_left _ _).trans (by linarith)
  have hFar (e : ℝ) (he : e ≤ a) (i : Fin n) : e+2*Real.sqrt s < eigenvalue x i := by
    have hL' := hL (Set.mem_range_self i)
    change L ≤ eigenvalue x i at hL'
    have ha' : a ≤ L-2*Real.sqrt s-1 := min_le_right _ _
    linarith
  have hzero (e : ℝ) (he : e ∈ Iic a) : freeDensity x s e = 0 := by
    rw [← im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn x hs e,
      stieltjesVector_im_eq_zero_of_im,zero_div]
    exact freeBranchPoint_im_eq_zero_of_far (eigenvalue x) hs e fun i => by
      have hi := hFar e he i
      rw [abs_of_neg (by linarith [Real.sqrt_nonneg s])]
      linarith
  have hfa := freeBranchCDF_eq_zero_of_far_left (eigenvalue x) hs a (hFar a le_rfl)
  have hunion : Ioc a E ∪ Iic a = Iic E := by
    ext e
    simp only [mem_union,mem_Ioc,mem_Iic]
    constructor
    · rintro (h|h)
      · exact h.2
      · exact h.trans ha
    · intro h
      by_cases he : e ≤ a
      · exact Or.inr he
      · exact Or.inl ⟨lt_of_not_ge he,h⟩
  have h := freeBranchCDF_sub_eq_integral_freeDensity hn x hs a E
  rw [hfa,sub_zero] at h
  rw [← hunion,integral_union_eq_left_of_forall measurableSet_Iic hzero,
    ← intervalIntegral.integral_of_le ha]
  exact h

omit [Fintype ι] [Nonempty ι] in
/-- The scalar free density has total probability mass one. -/
theorem integral_freeDensity_eq_one {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s : ℝ} (hs : 0 < s) :
    ∫ e, freeDensity x s e = 1 := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨U, hU⟩ := (Set.finite_range (eigenvalue x)).bddAbove
  let b := U+2*Real.sqrt s+1
  have hFar (e : ℝ) (he : b ≤ e) (i : Fin n) : eigenvalue x i+2*Real.sqrt s < e := by
    have hU' := hU (Set.mem_range_self i)
    change eigenvalue x i ≤ U at hU'
    dsimp [b] at he
    linarith
  have hzero (e : ℝ) (he : e ∈ Ioi b) : freeDensity x s e = 0 := by
    rw [← im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn x hs e,
      stieltjesVector_im_eq_zero_of_im,zero_div]
    exact freeBranchPoint_im_eq_zero_of_far (eigenvalue x) hs e fun i => by
      have hi := hFar e he.le i
      rw [abs_of_pos (by linarith [Real.sqrt_nonneg s])]
      linarith
  have hfb := freeBranchCDF_eq_one_of_far_right (eigenvalue x) hs b (hFar b le_rfl)
  have hunion : Iic b ∪ Ioi b = univ := by
    ext e
    simp only [mem_union,mem_Iic,mem_Ioi,mem_univ,iff_true]
    exact le_or_gt _ _
  rw [← setIntegral_univ, ← hunion, integral_union_eq_left_of_forall measurableSet_Ioi hzero,
    ← freeBranchCDF_eq_integral_Iic_freeDensity hn x hs b]
  exact hfb

end LevyProbe
