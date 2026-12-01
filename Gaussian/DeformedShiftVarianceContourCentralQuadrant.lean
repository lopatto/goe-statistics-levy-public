module

public import Gaussian.DeformedShiftVarianceContourLogQuadrants
public import Gaussian.DeformedShiftVarianceContourHorizontalBounds

/-! After the logarithmic contour deformation, three middle-height edges
and one remote lower edge account for the difference of each sign pair. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

set_option maxHeartbeats 700000 in
theorem norm_deformedShiftVarianceContourAreaPair_sub_central_quadrant_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hgI : Integrable (deriv f)) (hχ : ContDiff ℝ 1 χ)
    {a b c d ε h H R : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hSub : Icc c d ⊆ Icc a b)
    (hε : 0 < ε) (hεh : ε ≤ h) (hhH : h ≤ H) (hhR : h ≤ R)
    (hSmall : 4*Real.sqrt t ≤ h) (hSmallR : Real.sqrt t ≤ R/8)
    (hSpect : ∀ j, |eigenvalue u j| ≤ R/8)
    (hχB : ∀ y, |χ y| ≤ 1) (hχPlus : χ H=0) (hχMinus : χ (-H)=0)
    (hA : ∀ y, ε ≤ |y| → |y| ≤ H → helfferDbarTwice f χ a y=0)
    (hB : ∀ y, ε ≤ |y| → |y| ≤ H → helfferDbarTwice f χ b y=0)
    (hC : ∀ y, ε ≤ |y| → |y| ≤ h → helfferDbarTwice f χ c y=0)
    (hD : ∀ y, ε ≤ |y| → |y| ≤ h → helfferDbarTwice f χ d y=0)
    (ha : deriv f a=0 ∧ deriv (deriv f) a=0) (hb : deriv f b=0 ∧ deriv (deriv f) b=0)
    (hc : deriv f c=0 ∧ deriv (deriv f) c=0) (hd : deriv f d=0 ∧ deriv (deriv f) d=0)
    (hRemote : ∀ x ∉ Icc c d, deriv f x ≠ 0 → R ≤ |x|) (s q : Bool) :
    let D := deformedShiftVarianceContourStrip a b ε H
    let D' := deformedShiftVarianceContourStrip c d ε h
    let K := deformedShiftVarianceContourActual u t
    ‖deformedShiftVarianceContourAreaPair f f χ (D s) (D q) K -
      deformedShiftVarianceContourAreaPair f f χ (D' s) (D' q) K‖ ≤
      (135*Real.sqrt t/h)*(∫ x, |deriv f x|)^2 := by
  intro D D' K
  let y := deformedShiftVarianceContourHeight
  let g := deriv f
  let L := deformedShiftVarianceContourLog u t
  let Q (y v : ℝ) := deformedShiftVarianceContourHorizontalPair g g χ a b y v L
  let Q' (y v : ℝ) := deformedShiftVarianceContourHorizontalPair g g χ c d y v L
  let o := (if s then (1:ℂ) else -1)*(if q then (1:ℂ) else -1)
  let B := (∫ x, |g x|)^2
  let M := 27*Real.sqrt t/h
  have hh : 0 < h := hε.trans_le hεh
  have hR : 0 < R := hh.trans_le hhR
  have hB₀ : 0 ≤ B := sq_nonneg _
  have hM : 0 ≤ M := by unfold M; positivity
  have hAbs (v : ℝ) (hv : 0 ≤ v) (p : Bool) : |y v p| = v := by
    cases p <;> simp [y,deformedShiftVarianceContourHeight,abs_of_nonneg hv]
  have hNZ {v : ℝ} (hv : 0 < v) (p : Bool) : y v p ≠ 0 :=
    abs_pos.mp (by rw [hAbs v hv.le p]; exact hv)
  have h₁ : deformedShiftVarianceContourAreaPair f f χ (D s) (D q) K =
      o*(Q (y H s) (y H q)-Q (y ε s) (y H q)-Q (y H s) (y ε q)+Q (y ε s) (y ε q)) :=
    deformedShiftVarianceContourAreaPair_actual_eq_logHorizontals_of_endpoints hn u ht hf hχ hab hε
      (hεh.trans hhH) hA hB ha.1 ha.2 hb.1 hb.2 s q
  have h₂ : deformedShiftVarianceContourAreaPair f f χ (D' s) (D' q) K =
      o*(Q' (y h s) (y h q)-Q' (y ε s) (y h q)-Q' (y h s) (y ε q)+Q' (y ε s) (y ε q)) :=
    deformedShiftVarianceContourAreaPair_actual_eq_logHorizontals_of_endpoints hn u ht hf hχ hcd hε
      hεh hC hD hc.1 hc.2 hd.1 hd.2 s q
  have hχH (p : Bool) : χ (y H p)=0 := by
    cases p <;> simp [y,deformedShiftVarianceContourHeight,hχPlus,hχMinus]
  have h₁' : deformedShiftVarianceContourAreaPair f f χ (D s) (D q) K = o*Q (y ε s) (y ε q) := by
    rw [h₁]
    have hQ (v w : ℝ) (hV : χ v=0 ∨ χ w=0) : Q v w=0 :=
      deformedShiftVarianceContourHorizontalPair_eq_zero_of_cutoff hV
    rw [hQ _ _ (Or.inl (hχH s)),hQ _ _ (Or.inr (hχH q)),hQ _ _ (Or.inl (hχH s))]
    simp
  have hg : ContDiff ℝ 2 g := (contDiff_succ_iff_deriv.mp hf).2.2
  have hL := analyticOnNhd_uncurry_deformedShiftVarianceContourLog hn u ht
  have hZ (x η : ℝ) : ((x:ℂ)+(η:ℂ)*Complex.I).im = η := by simp [Complex.mul_im]
  have hRe (x η : ℝ) : ((x:ℂ)+(η:ℂ)*Complex.I).re = x := by simp [Complex.mul_re]
  have hHigh {v w : ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (hH : h ≤ |v| ∨ h ≤ |w|) :
      ‖Q' v w‖ ≤ M*B := by
    apply norm_deformedShiftVarianceContourHorizontalPair_le hg hgI hχ.continuous hcd hv hw
      hc.1 hd.1 hL (hχB v) (hχB w) hM
    intro p _ _ _
    exact norm_deformedShiftVarianceContourFilteredLog_le_of_high hn u ht hh
      (by rw [hZ]; exact hv) (by rw [hZ]; exact hw) (by simpa only [hZ] using hH) hSmall
  have hRem : ‖Q (y ε s) (y ε q)-Q' (y ε s) (y ε q)‖ ≤ (54*Real.sqrt t/h)*B := by
    have hRemoteK :
        ‖Q (y ε s) (y ε q)-Q' (y ε s) (y ε q)‖ ≤ (54*Real.sqrt t/R)*B := by
      apply norm_deformedShiftVarianceContourHorizontalPair_sub_le hg hgI hχ.continuous hab hcd hSub
        (hNZ hε s) (hNZ hε q) ha.1 hb.1 hc.1 hd.1 hL (hχB _) (hχB _) (by positivity)
      intro p hp hp₁ hp₂
      have hεR : ε ≤ R := hεh.trans hhR
      have hFar : (R ≤ |p.1| ∧ |y ε s| ≤ R) ∨ (R ≤ |p.2| ∧ |y ε q| ≤ R) := by
        by_cases hP : p.1 ∈ Icc c d
        · exact Or.inr ⟨hRemote p.2 (fun h => hp.2 ⟨hP,h⟩) hp₂,by rw [hAbs ε hε.le q]; exact hεR⟩
        · exact Or.inl ⟨hRemote p.1 hP hp₁,by rw [hAbs ε hε.le s]; exact hεR⟩
      exact norm_deformedShiftVarianceContourFilteredLog_le_of_remote hn u ht hR
        (by rw [hZ]; exact hNZ hε s) (by rw [hZ]; exact hNZ hε q)
        (by simpa only [hZ,hRe] using hFar) hSmallR hSpect
    exact hRemoteK.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) hh hhR) hB₀)
  have hHH := hHigh (hNZ hh s) (hNZ hh q) (Or.inl (hAbs h hh.le s).ge)
  have hLH := hHigh (hNZ hε s) (hNZ hh q) (Or.inr (hAbs h hh.le q).ge)
  have hHL := hHigh (hNZ hh s) (hNZ hε q) (Or.inl (hAbs h hh.le s).ge)
  have ho : ‖o‖=1 := by cases s <;> cases q <;> norm_num [o,norm_mul]
  rw [h₁',h₂,← mul_sub,norm_mul,ho,one_mul]
  let X := Q (y ε s) (y ε q)-Q' (y ε s) (y ε q)
  let U := Q' (y h s) (y h q)
  let V := Q' (y ε s) (y h q)
  let W := Q' (y h s) (y ε q)
  have hEq : Q (y ε s) (y ε q)-
      (Q' (y h s) (y h q)-Q' (y ε s) (y h q)-Q' (y h s) (y ε q)+Q' (y ε s) (y ε q)) =
      X-U+V+W := by unfold X U V W; ring
  rw [hEq]
  calc
    _ ≤ ‖X‖+‖U‖+‖V‖+‖W‖ :=
      (norm_add_le (X-U+V) W).trans (add_le_add
        ((norm_add_le (X-U) V).trans (add_le_add (norm_sub_le X U) le_rfl)) le_rfl)
    _ ≤ (54*Real.sqrt t/h)*B+M*B+M*B+M*B := add_le_add (add_le_add (add_le_add hRem hHH) hLH) hHL
    _ = _ := by unfold M B g; ring

end LevyProbe
