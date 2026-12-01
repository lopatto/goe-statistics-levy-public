module

public import Gaussian.DeformedShiftT2PairedNestedContour
public import Gaussian.DeformedShiftT2InnerContourBalance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true joint T2 error uses the inner and outer contour envelopes together. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped ComplexConjugate ContDiff Interval

namespace LevyProbe

set_option maxHeartbeats 600000 in
/-- Bound the genuine two-variable contour from the uniform product of
its outer Ward profile and its inner deletion profile. The exterior
complex phase coefficient is included in the resulting scalar bound. -/
theorem norm_deformedShiftT2_nested_envelope_le
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ) (hEven : ∀ y, χ (-y) = χ y)
    {a b ell q t h N A B C U V R s : ℝ} (hab : a ≤ b) (hEll : 0 < ell)
    (hEllQ : ell ≤ q) (hQt : q ≤ t) (hTh : t ≤ h) (hN : 0 < N) (hA : 0 < A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hFlat : ∀ y ∈ [[ell,h]], χ y = 1) (hFlat' : ∀ y ∈ [[ell,h]], deriv χ y = 0)
    (hL₁ : (∫ x in a..b, |deriv f x|) ≤ B) (hL₂ : (∫ x in a..b, |deriv (deriv f) x|) ≤ B/q)
    {S : Set ℂ} (hS : IsOpen S)
    (hRect : ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]], (x:ℂ)+(y:ℂ)*Complex.I ∈ S ∧ conj ((x:ℂ)+(y:ℂ)*Complex.I) ∈ S)
    {F : ℝ → ℂ → ℂ → ℂ}
    (hHol : ∀ r ∈ ({s,-s} : Set ℝ), DifferentiableOn ℂ (fun p : ℂ × ℂ => F r p.1 p.2)
      (S ×ˢ {v : ℂ | v.im ≠ 0}))
    (hReflect : ∀ r z v, z.im ≠ 0 → v.im ≠ 0 → F r (conj z) (conj v) = conj (F (-r) z v)) :
    let L (u : ℝ) := u+t/(2*A)
    let E (y : ℝ) := deformedShiftT2OuterHeightEnvelope N t A y
    let H (r : ℝ) (z : ℂ) := helfferDbarTwiceTwoSignIntegral f χ a b ell h (F r z)
    (∀ r ∈ ({s,-s} : Set ℝ), ∀ x ∈ [[a,b]], ∀ y ∈ [[ell,h]],
      ∀ z ∈ ({(x:ℂ)+(y:ℂ)*Complex.I, conj ((x:ℂ)+(y:ℂ)*Complex.I)} : Set ℂ),
      ∀ v ∈ [[a,b]], ∀ u ∈ [[ell,h]],
        ‖F r z ((v:ℂ)+(u:ℂ)*Complex.I)‖ ≤ C*E y*(U*t/(L u*u^2)+V/(L u*u)+R*t/(Real.sqrt N*L u*u^((5:ℝ)/2)))) →
    ‖(Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*helfferDbarTwiceTwoSignIntegral f χ a b ell h (H s)‖ ≤
      (2*A*B^2*|s| * (4*C/(2*Real.pi)))*Real.sqrt (t/N)*(10*A+4+Real.log (h/t))*
        (U*(Real.log (q/ell)+3)/q+V*(Real.log (h/q)+3)/t+6*R/(q*Real.sqrt (N*ell))) := by
  intro L E H hPoint
  have hQh := hQt.trans hTh
  have hEllh := hEllQ.trans hQh
  have ht := (hEll.trans_le hEllQ).trans_le hQt
  let I := U*(Real.log (q/ell)+3)/q+V*(Real.log (h/q)+3)/t+6*R/(q*Real.sqrt (N*ell))
  have hI : 0 ≤ I := by
    have hq := hEll.trans_le hEllQ
    have hLog₁ := Real.log_nonneg ((one_le_div hEll).mpr hEllQ)
    have hLog₂ := Real.log_nonneg ((one_le_div hq).mpr hQh)
    unfold I
    exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg hU (by positivity)) hq.le)
      (div_nonneg (mul_nonneg hV (by positivity)) ht.le)) (by positivity)
  let S₀ : Set ℂ := {v | v.im ≠ 0}
  have hS₀ : IsOpen S₀ := (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hInnerRect (v : ℝ) (_ : v ∈ [[a,b]]) (u : ℝ) (hu : u ∈ [[ell,h]]) :
      (v:ℂ)+(u:ℂ)*Complex.I ∈ S₀ := by
    rw [uIcc_of_le hEllh] at hu
    simpa [S₀,Complex.mul_im] using (hEll.trans_le hu.1).ne'
  have hPos (r : ℝ) (hr : r ∈ ({s,-s} : Set ℝ)) (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ)
      (hy : y ∈ [[ell,h]]) (z : ℂ)
      (hz : z ∈ ({(x:ℂ)+(y:ℂ)*Complex.I,conj ((x:ℂ)+(y:ℂ)*Complex.I)} : Set ℂ)) :
      ‖helfferDbarTwiceRectangleIntegral f χ a b ell h (F r z)‖ ≤ 2*A*B*C*E y*I := by
    have hzS : z ∈ S := by
      simp only [mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact (hRect x hx y hy).1
      · exact (hRect x hx y hy).2
    have hZ : DifferentiableOn ℂ (F r z) S₀ :=
      (hHol r hr).comp ((differentiable_const z).prodMk differentiable_id).differentiableOn
        (fun _ hv => ⟨hzS,hv⟩)
    have hy₀ : 0 < y := by rw [uIcc_of_le hEllh] at hy; exact hEll.trans_le hy.1
    have hE : 0 ≤ C*E y := by unfold E deformedShiftT2OuterHeightEnvelope; positivity
    have h := norm_integral_deformedShiftT2_inner_positive_contour_le hf hχ hab hEll hEllQ hQh hN ht hA
      hB (mul_nonneg hE hU) (mul_nonneg hE hV) (mul_nonneg hE hR) ha hb hFlat hFlat' hL₁ hL₂ hS₀
      hInnerRect hZ (fun v hv u hu => (hPoint r hr x hx y hy z hz v hv u hu).trans_eq (by ring))
    exact h.trans_eq (by unfold I; ring)
  have hPoint' (r : ℝ) (hr : r ∈ ({s,-s} : Set ℝ)) (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ)
      (hy : y ∈ [[ell,h]]) : ‖H r ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ (4*A*B*C*I)*E y := by
    let z := (x:ℂ)+(y:ℂ)*Complex.I
    have hz : z.im ≠ 0 := hInnerRect x hx y hy
    have hzc : (conj z).im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using hz
    have hr' : -r ∈ ({s,-s} : Set ℝ) := by
      simp only [mem_insert_iff,mem_singleton_iff] at hr ⊢
      rcases hr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    have hLow : helfferDbarTwiceRectangleIntegral f χ a b (-h) (-ell) (F r z) =
        conj (helfferDbarTwiceRectangleIntegral f χ a b ell h (F (-r) (conj z))) :=
      helfferDbarTwiceRectangleIntegral_lower_eq_conj_upper hEven hab hEll hEllh
        (fun v hv => by simpa only [Complex.conj_conj] using hReflect r (conj z) v hzc hv)
    change ‖helfferDbarTwiceTwoSignIntegral f χ a b ell h (F r z)‖ ≤ _
    unfold helfferDbarTwiceTwoSignIntegral
    rw [hLow]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj]
    exact (add_le_add (hPos r hr x hx y hy z (by simp [z]))
      (hPos (-r) hr' x hx y hy (conj z) (by simp [z]))).trans_eq (by ring)
  have hOuter := norm_integral_deformedShiftT2_paired_nested_contour_le hf hχ hEven hab hEll
    (hEllQ.trans hQt) hTh hN ht hA (show 0 ≤ 4*A*B*C*I by positivity) hB ha hb hFlat hFlat' hL₁
    hf hχ hEven hab hEll hEllh hS (fun x hx y hy => (hRect x hx y hy).1) hHol hReflect hPoint'
  have hNorm : ‖Complex.I*(s:ℂ)/(2*(Real.pi:ℂ))‖ = |s|/(2*Real.pi) := by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
    norm_num [Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [norm_mul,hNorm]
  exact (mul_le_mul_of_nonneg_left hOuter (by positivity)).trans_eq (by unfold I; ring)

end LevyProbe
