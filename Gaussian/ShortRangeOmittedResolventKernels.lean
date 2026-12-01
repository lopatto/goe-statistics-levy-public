module

public import Gaussian.ScalarEquation

/-! Real and Poisson kernels for the omitted-force estimates of LSY Lemma 3.8. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The regularized real reciprocal as a function of the signed displacement. -/
def shortRangeRealResolvent (η d : ℝ) : ℝ := d/(d^2+η^2)

/-- The unnormalized Poisson kernel as a function of the signed displacement. -/
def shortRangePoisson (η d : ℝ) : ℝ := η/(d^2+η^2)

theorem shortRangeResolvent_denom_pos {η d : ℝ} (hη : 0 < η) : 0 < d^2+η^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)

theorem shortRangePoisson_nonneg {η : ℝ} (hη : 0 ≤ η) (d : ℝ) :
    0 ≤ shortRangePoisson η d :=
  div_nonneg hη (by positivity)

theorem shortRangePoisson_le_inv {η : ℝ} (hη : 0 < η) (d : ℝ) :
    shortRangePoisson η d ≤ η⁻¹ := by
  unfold shortRangePoisson
  apply (div_le_iff₀ (shortRangeResolvent_denom_pos hη)).2
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hη).2
  nlinarith only [sq_nonneg d]

theorem abs_shortRangeRealResolvent_le_inv {η : ℝ} (hη : 0 < η) (d : ℝ) :
    |shortRangeRealResolvent η d| ≤ η⁻¹ := by
  have hDen : 0 < d^2+η^2 := shortRangeResolvent_denom_pos hη
  rw [shortRangeRealResolvent,abs_div,abs_of_pos hDen]
  apply (div_le_iff₀ hDen).2
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hη).2
  nlinarith only [sq_nonneg (|d|-η),sq_abs d,mul_nonneg (abs_nonneg d) hη.le]

/-- On distances at least the bulk cutoff radius, replacing the singular reciprocal by
its real regularization costs at most the height-to-radius ratio times the Poisson kernel. -/
theorem abs_inv_sub_shortRangeRealResolvent_le {η G d : ℝ}
    (hη : 0 < η) (hηG : η ≤ G) (hd : G ≤ |d|) :
    |d⁻¹-shortRangeRealResolvent η d| ≤ 2*(η/G)*shortRangePoisson G d := by
  have hG := hη.trans_le hηG
  have hD := hG.trans_le hd
  have hd0 : d ≠ 0 := abs_pos.1 hD
  have hηDen : 0 < d^2+η^2 := shortRangeResolvent_denom_pos hη
  have hGDen : 0 < d^2+G^2 := shortRangeResolvent_denom_pos hG
  have hEq : d⁻¹-shortRangeRealResolvent η d = η^2/(d*(d^2+η^2)) := by
    unfold shortRangeRealResolvent
    field_simp
    ring
  rw [hEq,abs_div,abs_mul,abs_of_nonneg (sq_nonneg η),abs_of_pos hηDen]
  calc
    _ = (η^2/|d|)/(d^2+η^2) := by rw [div_div]
    _ ≤ η/(d^2+η^2) := by
      apply (div_le_div_iff_of_pos_right hηDen).2
      apply (div_le_iff₀ hD).2
      nlinarith only [mul_le_mul_of_nonneg_left (hηG.trans hd) hη.le]
    _ ≤ 2*η/(d^2+G^2) := by
      apply (div_le_div_iff₀ hηDen hGDen).2
      have hSq : G^2 ≤ d^2 := by nlinarith only [sq_abs d,mul_self_le_mul_self hG.le hd]
      nlinarith only [mul_le_mul_of_nonneg_left hSq hη.le,
        mul_nonneg hη.le (sq_nonneg η)]
    _ = _ := by unfold shortRangePoisson; field_simp

/-- Moving the energy or a matched quantile by a small fraction of the cutoff radius
changes the off-center reciprocal by a Poisson-weighted displacement error. -/
theorem abs_inv_sub_inv_le_shortRangePoisson {a b e L : ℝ}
    (hL : 0 < L) (he : 0 ≤ e) (heL : e ≤ L/2)
    (hMove : |a-b| ≤ e) (hb : L ≤ |b|) :
    |a⁻¹-b⁻¹| ≤ 4*(e/L)*shortRangePoisson L b := by
  have hb0 : 0 < |b| := hL.trans_le hb
  have hTriangle : |b| ≤ |a|+e := calc
    _ = |a+(b-a)| := by congr 1; ring
    _ ≤ |a|+|b-a| := abs_add_le ..
    _ ≤ _ := by rw [abs_sub_comm b a]; exact add_le_add_right hMove _
  have ha : |b|/2 ≤ |a| := by linarith only [heL,hb,hTriangle]
  have ha0 : 0 < |a| := (half_pos hb0).trans_le ha
  have hA : a ≠ 0 := abs_pos.1 ha0
  have hB : b ≠ 0 := abs_pos.1 hb0
  have hDen := mul_pos ha0 hb0
  have hDen' : 0 < b^2+L^2 := shortRangeResolvent_denom_pos hL
  have hEq : a⁻¹-b⁻¹ = (b-a)/(a*b) := by field_simp
  rw [hEq,abs_div,abs_mul,abs_sub_comm b a]
  calc
    _ ≤ e/(|a| * |b|) := (div_le_div_iff_of_pos_right hDen).2 hMove
    _ ≤ 4*e/(b^2+L^2) := by
      apply (div_le_div_iff₀ hDen hDen').2
      have hSq : L^2 ≤ b^2 := by nlinarith only [sq_abs b,mul_self_le_mul_self hL.le hb]
      have hMul := mul_le_mul_of_nonneg_right ha hb0.le
      have hCross : b^2+L^2 ≤ 4*(|a| * |b|) := by nlinarith only [sq_abs b,hSq,hMul]
      nlinarith only [mul_le_mul_of_nonneg_left hCross he]
    _ = _ := by unfold shortRangePoisson; field_simp

/-- A matched point's regularized reciprocal difference is controlled by the sum of
the empirical and reference Poisson kernels at the same height. -/
theorem abs_shortRangeRealResolvent_sub_le_shortRangePoisson {η a b : ℝ} (hη : 0 < η) :
    |shortRangeRealResolvent η a-shortRangeRealResolvent η b| ≤
      (|a-b|/(2*η))*(shortRangePoisson η a+shortRangePoisson η b) := by
  let A := a^2+η^2
  let B := b^2+η^2
  have hA : 0 < A := shortRangeResolvent_denom_pos hη
  have hB : 0 < B := shortRangeResolvent_denom_pos hη
  have hAB := mul_pos hA hB
  have hEq : shortRangeRealResolvent η a-shortRangeRealResolvent η b =
      ((a-b)*(η^2-a*b))/(A*B) := by
    unfold shortRangeRealResolvent
    dsimp [A,B] at *
    field_simp
    ring
  have hProd : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_abs a,sq_abs b,sq_nonneg (|a|-|b|)]
  have hh : |η^2-a*b| ≤ (A+B)/2 := calc
    _ ≤ |η^2|+|a*b| := abs_sub ..
    _ ≤ (A+B)/2 := by
      rw [abs_of_nonneg (sq_nonneg η)]
      dsimp [A,B]
      linarith only [hProd]
  rw [hEq,abs_div,abs_mul,abs_of_pos hAB]
  calc
    _ ≤ (|a-b| *((A+B)/2))/(A*B) :=
      (div_le_div_iff_of_pos_right hAB).2 (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    _ = _ := by
      change (|a-b| *((A+B)/2))/(A*B) = (|a-b|/(2*η))*(η/A+η/B)
      field_simp
      ring

/-- The two real kernels have the signs of `−Re m` and `Im m` in the manuscript's
Stieltjes convention. -/
theorem shortRangeResolvent_complex_parts (E η x : ℝ) :
    let s : ℂ := ((x:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I))⁻¹
    s.re = -shortRangeRealResolvent η (E-x) ∧ s.im = shortRangePoisson η (E-x) := by
  let z : ℂ := (x:ℂ)-((E:ℂ)+(η:ℂ)*Complex.I)
  have hre : z.re = x-E := by simp [z,Complex.mul_re]
  have him : z.im = -η := by simp [z,Complex.mul_im]
  have hsq : Complex.normSq z = (E-x)^2+η^2 := by
    rw [Complex.normSq_apply,hre,him]
    ring
  change z⁻¹.re = _ ∧ z⁻¹.im = _
  rw [Complex.inv_re,Complex.inv_im,hre,him,hsq]
  constructor
  · unfold shortRangeRealResolvent
    ring
  · unfold shortRangePoisson
    ring

end LevyProbe
