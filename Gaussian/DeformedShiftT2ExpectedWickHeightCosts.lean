module

public import Gaussian.DeformedShiftT2PairedHeightBudget

/-! Scalar height costs for the expected-to-free Wick coefficient errors. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The positive height cost of each reciprocal Schur factor, including
its product with the clipped derivative radius. -/
theorem deformedShiftT2ExpectedWick_height_costs {B A t r ell q h : ℝ}
    (hB : 0 ≤ B) (hA : 1 ≤ A) (hr : 0 < r) (htr : t ≤ r^2)
    (hEll : 0 < ell) (hEllQ : ell ≤ q) (hQt : q ≤ t) (hTh : t ≤ h) (hh₁ : h ≤ 1) :
    let J := deformedShiftT2PairedHeightBudget B ell q h
    let L (y : ℝ) := y+t/(2*A)
    let R (y : ℝ) := min (y/2) (r/4)
    let C := 36*B*(2*A)^2*(1+Real.log (h/ell))
    J (fun y => (L y)⁻¹) ≤ C ∧
    J (fun y => (L y)⁻¹*(Real.sqrt y)⁻¹) ≤ C/Real.sqrt t ∧
    J (fun y => (L y)⁻¹*y⁻¹) ≤ C/t ∧
    J (fun y => (L y)⁻¹*(y*Real.sqrt y)⁻¹) ≤ C/(t*Real.sqrt q) ∧
    J (fun y => (L y)⁻¹*(R y)⁻¹*(Real.sqrt y)⁻¹) ≤ C/(t*Real.sqrt q) ∧
    J (fun y => (L y)⁻¹*(R y)⁻¹*(y*Real.sqrt y)⁻¹) ≤ C/(t*q*Real.sqrt ell) ∧
    J (fun y => (L y)⁻¹^2) ≤ C/t ∧
    J (fun y => (L y)⁻¹^2*(Real.sqrt y)⁻¹) ≤ C/(t*Real.sqrt t) ∧
    J (fun y => (L y)⁻¹^2*y⁻¹) ≤ C/t^2 ∧
    J (fun y => (L y)⁻¹^2*(y*Real.sqrt y)⁻¹) ≤ C/(t^2*Real.sqrt q) ∧
    J (fun y => (L y)⁻¹^2*(R y)⁻¹*y⁻¹) ≤ C/(t^2*q) ∧
    J (fun y => (L y)⁻¹^2*(R y)⁻¹*(y*Real.sqrt y)⁻¹) ≤ C/(t^2*q*Real.sqrt ell) := by
  intro J L R C
  let c := 2*A
  let K := 6*B*(1+Real.log (h/ell))
  let S := K*c^2
  let p (y : ℝ) := y⁻¹
  let p₁ (y : ℝ) := (y*Real.sqrt y)⁻¹
  let p₂ (y : ℝ) := (y^2)⁻¹
  let p₃ (y : ℝ) := (y^2*Real.sqrt y)⁻¹
  have hq := hEll.trans_le hEllQ
  have ht := hq.trans_le hQt
  have hQh := hQt.trans hTh
  have hh := ht.trans_le hTh
  have hc₁ : 1 ≤ c := by dsimp [c]; linarith only [hA]
  have hc := zero_lt_one.trans_le hc₁
  have hc₂ : c ≤ c^2 := by rw [pow_two]; exact le_mul_of_one_le_left hc.le hc₁
  have hSt := Real.sqrt_pos.mpr ht
  have hSq := Real.sqrt_pos.mpr hq
  have hSe := Real.sqrt_pos.mpr hEll
  have hRSt : Real.sqrt t ≤ r := (Real.sqrt_le_iff.mpr ⟨hr.le,htr⟩)
  have hRSq := (Real.sqrt_le_sqrt hQt).trans hRSt
  have hq₁ := hQh.trans hh₁
  have hSq₁ : Real.sqrt q ≤ 1 := (Real.sqrt_le_sqrt hq₁).trans_eq Real.sqrt_one
  have hSe₁ : Real.sqrt ell ≤ 1 := (Real.sqrt_le_sqrt (hEllQ.trans hq₁)).trans_eq Real.sqrt_one
  have hRq : q ≤ r := by
    have h := mul_le_of_le_one_right hSq.le hSq₁
    rw [← pow_two,Real.sq_sqrt hq.le] at h
    exact h.trans hRSq
  have hLog : 0 ≤ Real.log (h/ell) := Real.log_nonneg ((one_le_div₀ hEll).mpr (hEllQ.trans hQh))
  have hK : 0 ≤ K := by unfold K; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hC : C = 6*S := by unfold C S K c; ring
  have hPos (y : ℝ) (hy : y ∈ Icc ell h) : 0 < y := hEll.trans_le hy.1
  have hLC : ContinuousOn (fun y => (L y)⁻¹) (Icc ell h) := by
    refine (continuousOn_id.add continuousOn_const).inv₀ ?_
    exact fun y hy => (add_pos (hPos y hy) (div_pos ht hc)).ne'
  have hRC : ContinuousOn (fun y => (R y)⁻¹) (Icc ell h) := by
    refine (((continuous_id.div_const 2).min continuous_const).continuousOn).inv₀ ?_
    exact fun y hy => (lt_min (div_pos (hPos y hy) (by norm_num)) (by positivity)).ne'
  have hsC : ContinuousOn (fun y : ℝ => (Real.sqrt y)⁻¹) (Icc ell h) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun y hy => (Real.sqrt_pos.mpr (hPos y hy)).ne'
  have hpC : ContinuousOn p (Icc ell h) := continuousOn_id.inv₀ fun y hy => (hPos y hy).ne'
  have hp₁C : ContinuousOn p₁ (Icc ell h) := by
    refine (continuousOn_id.mul Real.continuous_sqrt.continuousOn).inv₀ ?_
    exact fun y hy => (mul_pos (hPos y hy) (Real.sqrt_pos.mpr (hPos y hy))).ne'
  have hp₂C : ContinuousOn p₂ (Icc ell h) := by
    refine (continuousOn_id.pow 2).inv₀ ?_
    exact fun y hy => (pow_pos (hPos y hy) 2).ne'
  have hp₃C : ContinuousOn p₃ (Icc ell h) := by
    refine ((continuousOn_id.pow 2).mul Real.continuous_sqrt.continuousOn).inv₀ ?_
    exact fun y hy => (mul_pos (pow_pos (hPos y hy) 2) (Real.sqrt_pos.mpr (hPos y hy))).ne'
  obtain ⟨hp,hp₁,hp₂,hp₃⟩ := deformedShiftT2PairedHeightBudget_inverse_powers hB hEll hEllQ hQh
  have hp₀ : J p ≤ K := hp
  have hp₁' : J p₁ ≤ K/(Real.sqrt q) := hp₁.trans_eq (by unfold K; simp only [div_eq_mul_inv]; ring)
  have hp₂' : J p₂ ≤ K/q := hp₂.trans_eq (by unfold K; simp only [div_eq_mul_inv]; ring)
  have hp₃' : J p₃ ≤ K/(q*Real.sqrt ell) := hp₃.trans_eq (by unfold K; simp only [div_eq_mul_inv,mul_inv]; ring)
  have hscale {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc ell h)) (hg : ContinuousOn g (Icc ell h))
      {d M : ℝ} (hd : 0 ≤ d) (hfg : ∀ y ∈ Icc ell h, f y ≤ d*g y) (hM : J g ≤ M) : J f ≤ d*M := by
    have hJ := deformedShiftT2PairedHeightBudget_monoOn hB hEll hEllQ hQh hf (continuousOn_const.mul hg) hfg
    have he : J (fun y => d*g y) = d*J g := by
      simpa only [zero_mul,add_zero] using (deformedShiftT2PairedHeightBudget_linear_continuous
        (B:=B) (c:=d) (d:=0) hEllQ hQh hg (continuousOn_const (c:=(0:ℝ))))
    exact hJ.trans (he.le.trans (mul_le_mul_of_nonneg_left hM hd))
  have hlinear {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc ell h)) (hg : ContinuousOn g (Icc ell h))
      {d e : ℝ} : J (fun y => d*f y+e*g y) = d*J f+e*J g :=
    deformedShiftT2PairedHeightBudget_linear_continuous hEllQ hQh hf hg
  have hLpos (y : ℝ) (hy : 0 < y) : 0 < L y := add_pos hy (div_pos ht hc)
  have hLy (y : ℝ) : y ≤ L y := le_add_of_nonneg_right (div_nonneg ht.le hc.le)
  have hLt (y : ℝ) (hy : 0 < y) : (L y)⁻¹ ≤ c/t := by
    rw [← inv_div]
    exact inv_anti₀ (div_pos ht hc) (le_add_of_nonneg_left hy.le)
  have hHalf (y : ℝ) (hy : 0 < y) : (L y)⁻¹*(Real.sqrt y)⁻¹ ≤ (c/Real.sqrt t)*p y := by
    have hs := Real.sqrt_pos.mpr hy
    have hProd : Real.sqrt t*Real.sqrt y ≤ y+t := by
      nlinarith only [sq_nonneg (Real.sqrt t-Real.sqrt y),Real.sq_sqrt ht.le,Real.sq_sqrt hy.le]
    have he : c*L y = c*y+t := by
      change c*(y+t/c) = c*y+t
      rw [mul_add,mul_div_cancel₀ _ hc.ne']
    have hProd' : Real.sqrt t*Real.sqrt y ≤ c*L y := hProd.trans (by
      rw [he]; exact add_le_add_left (le_mul_of_one_le_left hy.le hc₁) _)
    have hNum : Real.sqrt t*y ≤ c*(L y*Real.sqrt y) := calc
      _ = (Real.sqrt t*Real.sqrt y)*Real.sqrt y := by rw [mul_assoc,← pow_two,Real.sq_sqrt hy.le]
      _ ≤ (c*L y)*Real.sqrt y := mul_le_mul_of_nonneg_right hProd' hs.le
      _ = _ := by ring
    change (L y)⁻¹*(Real.sqrt y)⁻¹ ≤ c/Real.sqrt t*y⁻¹
    rw [show c/Real.sqrt t*y⁻¹ = c/(Real.sqrt t*y) by simp only [div_eq_mul_inv,mul_inv]; ring]
    rw [← mul_inv,← one_div,div_le_div_iff₀ (mul_pos (hLpos y hy) hs) (mul_pos hSt hy),one_mul]
    exact hNum
  have hRinv (y : ℝ) (hy : 0 < y) : (R y)⁻¹ ≤ 2/y+4/r := by
    unfold R
    by_cases h₀ : y/2 ≤ r/4
    · rw [min_eq_left h₀,inv_div]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge h₀),inv_div]; exact le_add_of_nonneg_left (by positivity)
  have hpNonneg (y : ℝ) (hy : y ∈ Icc ell h) : 0 ≤ p y := inv_nonneg.mpr (hPos y hy).le
  have hp₁Nonneg (y : ℝ) (hy : y ∈ Icc ell h) : 0 ≤ p₁ y :=
    inv_nonneg.mpr (mul_nonneg (hPos y hy).le (Real.sqrt_nonneg _))
  have h_invL (y : ℝ) (hy : 0 < y) : (L y)⁻¹ ≤ p y := inv_anti₀ hy (hLy y)
  have h_invLsq (y : ℝ) (hy : 0 < y) : (L y)⁻¹^2 ≤ c^2/t^2 := by
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (hLpos y hy).le) (hLt y hy) 2).trans_eq (div_pow c t 2)
  have hA₀ : J (fun y => (L y)⁻¹) ≤ S := by
    apply hscale hLC hpC (by positivity : 0 ≤ c^2) _ hp₀ |>.trans_eq (by unfold S; ring)
    intro y hy
    exact (h_invL y (hPos y hy)).trans (le_mul_of_one_le_left (hpNonneg y hy) (hc₁.trans hc₂))
  have hAh : J (fun y => (L y)⁻¹*(Real.sqrt y)⁻¹) ≤ S/Real.sqrt t := by
    apply hscale (hLC.mul hsC) hpC (by positivity : 0 ≤ c^2/Real.sqrt t) _ hp₀ |>.trans_eq (by unfold S; ring)
    intro y hy
    exact (hHalf y (hPos y hy)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc₂ hSt.le) (hpNonneg y hy))
  have hA₁ : J (fun y => (L y)⁻¹*p y) ≤ S/t := by
    apply hscale (hLC.mul hpC) hpC (by positivity : 0 ≤ c^2/t) _ hp₀ |>.trans_eq (by unfold S; ring)
    intro y hy
    exact mul_le_mul_of_nonneg_right ((hLt y (hPos y hy)).trans (div_le_div_of_nonneg_right hc₂ ht.le))
      (hpNonneg y hy)
  have hA₁h : J (fun y => (L y)⁻¹*p₁ y) ≤ S/(t*Real.sqrt q) := by
    apply hscale (hLC.mul hp₁C) hp₁C (by positivity : 0 ≤ c^2/t) _ hp₁' |>.trans_eq
      (by unfold S; simp only [div_eq_mul_inv,mul_inv]; ring)
    intro y hy
    exact mul_le_mul_of_nonneg_right ((hLt y (hPos y hy)).trans (div_le_div_of_nonneg_right hc₂ ht.le))
      (hp₁Nonneg y hy)
  have hA₂h : J (fun y => (L y)⁻¹*p₃ y) ≤ S/(t*q*Real.sqrt ell) := by
    apply hscale (hLC.mul hp₃C) hp₃C (by positivity : 0 ≤ c^2/t) _ hp₃' |>.trans_eq
      (by unfold S; simp only [div_eq_mul_inv,mul_inv]; ring)
    intro y hy
    exact mul_le_mul_of_nonneg_right ((hLt y (hPos y hy)).trans (div_le_div_of_nonneg_right hc₂ ht.le))
      (by unfold p₃; positivity)
  have hB₀ : J (fun y => (L y)⁻¹^2) ≤ S/t := by
    apply hscale (hLC.pow 2) hpC (by positivity : 0 ≤ c^2/t) _ hp₀ |>.trans_eq (by unfold S; ring)
    intro y hy
    rw [pow_two]
    exact mul_le_mul ((hLt y (hPos y hy)).trans (div_le_div_of_nonneg_right hc₂ ht.le))
      (h_invL y (hPos y hy)) (inv_nonneg.mpr (hLpos y (hPos y hy)).le) (by positivity)
  have hBh : J (fun y => (L y)⁻¹^2*(Real.sqrt y)⁻¹) ≤ S/(t*Real.sqrt t) := by
    apply hscale ((hLC.pow 2).mul hsC) hpC (by positivity : 0 ≤ c^2/(t*Real.sqrt t)) _ hp₀ |>.trans_eq
      (by unfold S; ring)
    intro y hy
    change (L y)⁻¹^2*(Real.sqrt y)⁻¹ ≤ (c^2/(t*Real.sqrt t))*p y
    calc
      _ = (L y)⁻¹*((L y)⁻¹*(Real.sqrt y)⁻¹) := by ring
      _ ≤ (c/t)*((c/Real.sqrt t)*p y) :=
        mul_le_mul (hLt y (hPos y hy)) (hHalf y (hPos y hy))
          (mul_nonneg (inv_nonneg.mpr (hLpos y (hPos y hy)).le) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (by positivity)
      _ = _ := by unfold p; simp only [div_eq_mul_inv,mul_inv]; ring
  have hBS {f : ℝ → ℝ} (hf : ContinuousOn f (Icc ell h)) (h0 : ∀ y ∈ Icc ell h, 0 ≤ f y) {D : ℝ}
      (hD : J f ≤ D) : J (fun y => (L y)⁻¹^2*f y) ≤ (c^2/t^2)*D :=
    hscale ((hLC.pow 2).mul hf) hf (by positivity)
      (fun y hy => mul_le_mul_of_nonneg_right (h_invLsq y (hPos y hy)) (h0 y hy)) hD
  have hB₁ : J (fun y => (L y)⁻¹^2*p y) ≤ S/t^2 :=
    (hBS hpC hpNonneg hp₀).trans_eq (by unfold S; ring)
  have hB₁h : J (fun y => (L y)⁻¹^2*p₁ y) ≤ S/(t^2*Real.sqrt q) :=
    (hBS hp₁C hp₁Nonneg hp₁').trans_eq
      (by unfold S; simp only [div_eq_mul_inv,mul_inv]; ring)
  have hB₂ : J (fun y => (L y)⁻¹^2*p₂ y) ≤ S/(t^2*q) :=
    (hBS hp₂C (fun y hy => by unfold p₂; positivity) hp₂').trans_eq
      (by unfold S; simp only [div_eq_mul_inv,mul_inv]; ring)
  have hB₂h : J (fun y => (L y)⁻¹^2*p₃ y) ≤ S/(t^2*q*Real.sqrt ell) :=
    (hBS hp₃C (fun y hy => by unfold p₃; positivity) hp₃').trans_eq
      (by unfold S; simp only [div_eq_mul_inv,mul_inv]; ring)
  have hclip {f g g' : ℝ → ℝ} (hf : ContinuousOn f (Icc ell h))
      (hg : ContinuousOn g (Icc ell h)) (hg' : ContinuousOn g' (Icc ell h))
      (hfg : ∀ y ∈ Icc ell h, 0 ≤ f y*g y)
      (he : ∀ y ∈ Icc ell h, g' y = y⁻¹*g y) {D E : ℝ}
      (hD : J (fun y => f y*g' y) ≤ D) (hE : J (fun y => f y*g y) ≤ E) :
      J (fun y => f y*(R y)⁻¹*g y) ≤ 2*D+(4/r)*E := by
    have hPoint (y : ℝ) (hy : y ∈ Icc ell h) : f y*(R y)⁻¹*g y ≤
        2*(f y*g' y)+(4/r)*(f y*g y) := by
      have h := mul_le_mul_of_nonneg_right (hRinv y (hPos y hy)) (hfg y hy)
      rw [he y hy]
      convert h using 1 <;> (try simp only [div_eq_mul_inv]) <;> ring
    refine (deformedShiftT2PairedHeightBudget_monoOn hB hEll hEllQ hQh ((hf.mul hRC).mul hg)
      ((continuousOn_const.mul (hf.mul hg')).add (continuousOn_const.mul (hf.mul hg))) hPoint).trans ?_
    change J (fun y => 2*(f y*g' y)+(4/r)*(f y*g y)) ≤ _
    have hf' : ContinuousOn (fun y => f y*g' y) (Icc ell h) := hf.mul hg'
    have hg'' : ContinuousOn (fun y => f y*g y) (Icc ell h) := hf.mul hg
    rw [hlinear (d:=2) (e:=4/r) hf' hg'']
    exact add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num)) (mul_le_mul_of_nonneg_left hE (by positivity))
  have hpH (y : ℝ) : p₁ y = y⁻¹*(Real.sqrt y)⁻¹ := by unfold p₁; rw [mul_inv]
  have hpH₂ (y : ℝ) : p₃ y = y⁻¹*p₁ y := by unfold p₁ p₃; simp only [mul_inv]; ring
  have hpPow (y : ℝ) : p₂ y = y⁻¹*p y := by unfold p p₂; rw [← inv_pow,pow_two]
  have hAclip₀ := hclip hLC hsC hp₁C (fun y hy =>
    mul_nonneg (inv_nonneg.mpr (hLpos y (hPos y hy)).le) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (fun y _ => hpH y) hA₁h hAh
  have hAclip₁ := hclip hLC hp₁C hp₃C (fun y hy =>
    mul_nonneg (inv_nonneg.mpr (hLpos y (hPos y hy)).le) (hp₁Nonneg y hy)) (fun y _ => hpH₂ y) hA₂h hA₁h
  have hBclip₁ := hclip (hLC.pow 2) hpC hp₂C (fun y hy =>
    mul_nonneg (sq_nonneg ((L y)⁻¹)) (hpNonneg y hy)) (fun y _ => hpPow y) hB₂ hB₁
  have hBclip₁h := hclip (hLC.pow 2) hp₁C hp₃C (fun y hy =>
    mul_nonneg (sq_nonneg ((L y)⁻¹)) (hp₁Nonneg y hy))
    (fun y _ => hpH₂ y) hB₂h hB₁h
  have hTerm₀ : (4/r)*(S/Real.sqrt t) ≤ 4*S/(t*Real.sqrt q) := by
    calc
      _ ≤ (4/Real.sqrt t)*(S/Real.sqrt t) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hSt hRSt) (by positivity)
      _ = 4*S/t := by rw [div_mul_div_comm,← pow_two,Real.sq_sqrt ht.le]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos ht hSq) (mul_le_of_le_one_right ht.le hSq₁)
  have hTerm₁ {T : ℝ} (hT : 0 < T) : (4/r)*(S/(T*Real.sqrt q)) ≤ 4*S/(T*q*Real.sqrt ell) := by
    calc
      _ ≤ (4/Real.sqrt q)*(S/(T*Real.sqrt q)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hSq hRSq) (by positivity)
      _ = 4*S/(T*q) := by rw [div_mul_div_comm,mul_left_comm (Real.sqrt q) T,← pow_two,Real.sq_sqrt hq.le]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hT hq) hSe)
        (mul_le_of_le_one_right (mul_nonneg hT.le hq.le) hSe₁)
  have hTerm₂ : (4/r)*(S/t^2) ≤ 4*S/(t^2*q) := by
    calc
      _ ≤ (4/q)*(S/t^2) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hq hRq) (by positivity)
      _ = _ := by ring
  have hSC : S ≤ C := by rw [hC]; exact le_mul_of_one_le_left hS (by norm_num)
  refine ⟨hA₀.trans hSC,hAh.trans (div_le_div_of_nonneg_right hSC hSt.le),hA₁.trans (div_le_div_of_nonneg_right hSC ht.le),
    hA₁h.trans (div_le_div_of_nonneg_right hSC (by positivity)),?_,?_,
    hB₀.trans (div_le_div_of_nonneg_right hSC ht.le),hBh.trans (div_le_div_of_nonneg_right hSC (by positivity)),
    hB₁.trans (div_le_div_of_nonneg_right hSC (by positivity)),hB₁h.trans (div_le_div_of_nonneg_right hSC (by positivity)),?_,?_⟩
  · exact hAclip₀.trans ((add_le_add le_rfl hTerm₀).trans_eq (by rw [hC]; ring))
  · exact hAclip₁.trans ((add_le_add le_rfl (hTerm₁ ht)).trans_eq (by rw [hC]; ring))
  · exact hBclip₁.trans ((add_le_add le_rfl hTerm₂).trans_eq (by rw [hC]; ring))
  · exact hBclip₁h.trans ((add_le_add le_rfl (hTerm₁ (pow_pos ht 2))).trans_eq (by rw [hC]; ring))

end LevyProbe
