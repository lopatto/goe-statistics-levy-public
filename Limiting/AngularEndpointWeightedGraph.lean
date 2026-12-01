module

public import Limiting.AngularEndpointPolynomials
public import Limiting.AngularBetaGraphValue
public import Limiting.AngularOperatorCompletion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The real-endpoint beta identity on the completed weighted angular graph. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Polynomial
open scoped Topology Real Polynomial

namespace LevyProbe

private theorem continuous_poly_realEval (p : Polynomial ℂ) :
    Continuous (fun x : ℝ => p.eval (x:ℂ)) :=
  p.continuous.comp Complex.continuous_ofReal

private theorem hasDerivAt_poly_realEval (p : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => p.eval (y:ℂ)) (p.derivative.eval (x:ℂ)) x :=
  (p.hasDerivAt (x:ℂ)).comp_ofReal

private def angularPolynomialPair {r : ℝ} (hr : 0 < r) (p : Polynomial ℂ) : AngularProfilePair :=
  angularC1Pair hr (continuous_poly_realEval p) (continuous_poly_realEval p.derivative)

private theorem angularPolynomialPair_mem_graph {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (p : Polynomial ℂ) :
    angularPolynomialPair hr p ∈ angularWeightedGraphSpace hr₁ :=
  angularC1Pair_mem_graph hr hr₁ (continuous_poly_realEval p) (continuous_poly_realEval p.derivative)
    (hasDerivAt_poly_realEval p)

private theorem angularPolynomialPair_eqOn {r : ℝ} (hr : 0 < r) (p : Polynomial ℂ) :
    EqOn (fun x : ℝ => p.eval (x:ℂ))
      (fun x => (angularPolynomialPair hr p).1 (clampAngularSegment x)) (Icc 0 1) := by
  intro x hx
  change p.eval (x:ℂ) = p.eval (((clampAngularSegment x:AngularSegment):ℝ):ℂ)
  rw [show clampAngularSegment x = ⟨x,hx⟩ from clampAngularSegment_coe ⟨x,hx⟩]

private theorem exists_poly_primitive (p : Polynomial ℂ) : ∃ Q : Polynomial ℂ, Q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,by rw [Polynomial.derivative_add,hP,hQ]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n+1) (a/((n+1:ℕ):ℂ)),?_⟩
    rw [Polynomial.derivative_monomial,add_tsub_cancel_right,div_mul_cancel₀ _ (show ((n+1:ℕ):ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

private theorem exists_poly_near_complex_derivative {d : ℝ → ℂ} (hd : Continuous d) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ x ∈ Icc (0:ℝ) 1, ‖p.eval (x:ℂ)-d x‖ ≤ ε := by
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 _ (Complex.continuous_re.comp hd).continuousOn
    (ε/2) (half_pos hε)
  obtain ⟨Q,hQ⟩ := exists_polynomial_near_of_continuousOn 0 1 _ (Complex.continuous_im.comp hd).continuousOn
    (ε/2) (half_pos hε)
  let R := P.map Complex.ofRealHom+Polynomial.C Complex.I * Q.map Complex.ofRealHom
  refine ⟨R,fun x hx => ?_⟩
  have hR : R.eval (x:ℂ) = ((P.eval x:ℝ):ℂ)+Complex.I*((Q.eval x:ℝ):ℂ) := by
    unfold R
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    exact congrArg₂ (fun a b : ℂ => a+Complex.I*b)
      (Polynomial.eval_map_apply Complex.ofRealHom x)
      (Polynomial.eval_map_apply Complex.ofRealHom x)
  have hD : d x = ((d x).re:ℂ)+Complex.I*((d x).im:ℂ) := by apply Complex.ext <;> simp
  have hE : R.eval (x:ℂ)-d x = ((P.eval x-(d x).re:ℝ):ℂ)+
      Complex.I*((Q.eval x-(d x).im:ℝ):ℂ) := by
    rw [hR]
    conv_lhs => rw [hD]
    push_cast
    ring
  rw [hE]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hp := hP x hx
  have hq := hQ x hx
  simp only [Function.comp_apply] at hp hq
  linarith

private theorem exists_angularPolynomialPair_near_smooth {r : ℝ} (hr : 0 < r)
    {H d : ℝ → ℂ} (hH : Continuous H) (hd : Continuous d)
    (hDer : ∀ x, HasDerivAt H (d x) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ‖angularPolynomialPair hr p-angularC1Pair hr hH hd‖ ≤ ε := by
  obtain ⟨q,hq⟩ := exists_poly_near_complex_derivative hd hε
  obtain ⟨P,hP⟩ := exists_poly_primitive q
  let p := P+Polynomial.C (H 0-P.eval 0)
  have hp : p.derivative = q := by simp [p,hP]
  have hp0 : p.eval (0:ℂ) = H 0 := by simp [p]
  refine ⟨p,?_⟩
  let S := angularPolynomialPair hr p-angularC1Pair hr hH hd
  change max ‖S.1‖ ‖S.2‖ ≤ ε
  have hValue (x : ℝ) (hx : x ∈ Icc 0 1) : ‖p.eval (x:ℂ)-H x‖ ≤ ε := by
    let f (u : ℝ) := p.eval (u:ℂ)-H u
    have hF (u : ℝ) (_hu : u ∈ Icc 0 1) :
        HasDerivWithinAt f (q.eval (u:ℂ)-d u) (Icc 0 1) u := by
      change HasDerivWithinAt ((fun y : ℝ => p.eval (y:ℂ))-H) (q.eval (u:ℂ)-d u) (Icc 0 1) u
      simpa only [hp] using ((hasDerivAt_poly_realEval p u).sub (hDer u)).hasDerivWithinAt
    have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hF hq
      (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hx
    have hf0 : f 0 = 0 := by simp only [f,Complex.ofReal_zero,hp0,sub_self]
    rw [hf0,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] at h
    exact h.trans (mul_le_of_le_one_right hε.le hx.2)
  apply max_le
  · exact (ContinuousMap.norm_le _ hε.le).2 fun x => hValue x x.property
  · refine (ContinuousMap.norm_le _ hε.le).2 fun x => ?_
    let w := angularCenterWeight (x:ℝ)^r
    change ‖(w:ℂ)*p.derivative.eval (x:ℂ)-(w:ℂ)*d x‖ ≤ ε
    have hw : 0 ≤ w := Real.rpow_nonneg (abs_nonneg _) _
    rw [hp,← mul_sub,norm_mul,Complex.norm_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (hq x x.property) hw).trans
      (mul_le_of_le_one_left hε.le (Real.rpow_le_one (abs_nonneg _)
        (angularCenterWeight_le_one x.property) hr.le))

private theorem exists_angularPolynomialPair_near {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {F : AngularProfilePair} (hF : F ∈ angularWeightedGraphSpace hr₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ‖angularPolynomialPair hr p-F‖ < ε := by
  obtain ⟨u,hu,huF⟩ := exists_smoothAngularSeq hr hr₁ hF
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp huF (ε/2) (half_pos hε)).exists
  obtain ⟨H,d,hH,hd,hD,hRep⟩ := hu n
  obtain ⟨p,hp⟩ := exists_angularPolynomialPair_near_smooth hr hH hd hD (half_pos hε)
  rw [← hRep] at hp
  refine ⟨p,(norm_sub_le_norm_sub_add_norm_sub _ (u n) _).trans_lt ?_⟩
  rw [dist_eq_norm] at hn
  linarith

private theorem angularBetaOperator_poly_right {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (p : Polynomial ℂ) :
    angularBetaOperator β (fun x : ℝ => p.eval (x:ℂ)) 1 =
      ((Real.Gamma (1-β)/(β*Real.Gamma β):ℝ):ℂ) * p.eval (1:ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hD := angularBetaOperator_sub_of_weightedGraph hβ hβ₁ hr hr₁
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
      (angularPolynomialPair hr p) (angularPolynomialPair hr (-q))
      (angularPolynomialPair_mem_graph hr hr₁ p) (angularPolynomialPair_mem_graph hr hr₁ (-q))
      _ _ (angularPolynomialPair_eqOn hr p) (angularPolynomialPair_eqOn hr (-q))
    simp only [Polynomial.eval_neg,sub_neg_eq_add] at hD
    have hNeg : angularBetaOperator β (fun x : ℝ => -(q.eval (x:ℂ))) 1 =
        -(angularBetaOperator β (fun x : ℝ => q.eval (x:ℂ)) 1) := by
      simpa only [neg_one_mul] using angularBetaOperator_scale β (fun x : ℝ => q.eval (x:ℂ)) (-1) 1
    simp only [Polynomial.eval_add]
    rw [hD,hNeg,sub_neg_eq_add,hp,hq,mul_add]
  | monomial n a =>
    simp only [Polynomial.eval_monomial,one_pow,mul_one]
    rw [angularBetaOperator_scale,angularBetaOperator_monomial_right hβ hβ₁,mul_comm]

/-- `s1zomegammualpha`: the exact beta integral at the real endpoint
is evaluation at that endpoint on the full weighted graph. -/
theorem angularBetaOperator_endpoint_right_of_weightedGraph {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    (F : AngularProfilePair) (hF : F ∈ angularWeightedGraphSpace hr₁) (K : ℝ → ℂ)
    (hK : EqOn K (fun x => F.1 (clampAngularSegment x)) (Icc 0 1)) :
    angularBetaOperator β K 1 =
      ((Real.Gamma (1-β)/(β*Real.Gamma β):ℝ):ℂ) * F.1 ⟨1,zero_le_one,le_rfl⟩ := by
  let e : AngularSegment := ⟨1,zero_le_one,le_rfl⟩
  let c : ℂ := (Real.Gamma (1-β)/(β*Real.Gamma β):ℝ)
  obtain ⟨A,hA,hOp⟩ := exists_norm_angularBetaOperator_le_of_weightedGraph hβ hβ₁ hr hr₁
  let D := ‖angularBetaOperator β K 1-c*F.1 e‖
  by_contra hh
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hh)
  let ε := D/(A+‖c‖+1)
  have hDen : 0 < A+‖c‖+1 := by positivity
  have hε : 0 < ε := div_pos hD hDen
  obtain ⟨p,hp⟩ := exists_angularPolynomialPair_near hr hr₁ hF hε
  let P := angularPolynomialPair hr p
  let Q (x : ℝ) := p.eval (x:ℂ)
  have hP := angularPolynomialPair_mem_graph hr hr₁ p
  have hD' := angularBetaOperator_sub_of_weightedGraph hβ hβ₁ hr hr₁ e.property F P hF hP
    K Q hK (angularPolynomialPair_eqOn hr p)
  have hEq : EqOn (fun x => K x-Q x)
      (fun x => (F-P).1 (clampAngularSegment x)) (Icc 0 1) := by
    intro x hx
    change K x-Q x = F.1 (clampAngularSegment x)-P.1 (clampAngularSegment x)
    have hQ : Q x = P.1 (clampAngularSegment x) := angularPolynomialPair_eqOn hr p hx
    rw [hK hx,hQ]
  have h1 := hOp 1 e.property (F-P) (Submodule.sub_mem _ hF hP) _ hEq
  rw [hD'] at h1
  have h2 : ‖P.1 e-F.1 e‖ ≤ ‖P-F‖ :=
    ((P-F).1.norm_coe_le_norm e).trans (le_max_left _ _)
  have hPol : angularBetaOperator β Q 1 = c*P.1 e := angularBetaOperator_poly_right hβ hβ₁ hr hr₁ p
  have hUpper : D ≤ (A+‖c‖)*‖P-F‖ := by
    unfold D
    calc
      _ ≤ ‖angularBetaOperator β K 1-angularBetaOperator β Q 1‖+
            ‖angularBetaOperator β Q 1-c*F.1 e‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A*‖P-F‖+‖c‖*‖P-F‖ := by
        refine add_le_add (by simpa only [norm_sub_rev F P] using h1) ?_
        rw [hPol,← mul_sub,norm_mul]
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  have hBound : D ≤ (A+‖c‖)*ε := hUpper.trans
    (mul_le_mul_of_nonneg_left hp.le (add_nonneg hA (norm_nonneg _)))
  have hEqD : D = (A+‖c‖+1)*ε := by unfold ε; field_simp [hDen.ne']
  linarith only [hBound,hEqD,hε]

end LevyProbe
