module

public import Gaussian.GOEHermite
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Uniform oscillator amplitude estimates away from the Hermite turning point. -/

@[expose] public section

noncomputable section

open Set TauCeti

namespace LevyProbe

/-- The squared local frequency of the Hermite differential equation. -/
def hermiteOscillatorGap (n : ℕ) (x : ℝ) : ℝ := 2*(n : ℝ)+1-x^2

/-- Dividing the oscillator energy by the local frequency measures the
amplitude of the Hermite function and its derivative on a common scale. -/
def hermiteNormalizedEnergy (n : ℕ) (x : ℝ) : ℝ :=
  hermiteOscillatorEnergy n x/Real.sqrt (hermiteOscillatorGap n x)

private def hermiteEnergyCorrection (n : ℕ) (x : ℝ) : ℝ :=
  x/(hermiteOscillatorGap n x*Real.sqrt (hermiteOscillatorGap n x))

private theorem hasDerivAt_hermiteOscillatorGap (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteOscillatorGap n) (-2*x) x := by
  convert (hasDerivAt_const x (2*(n : ℝ)+1)).sub ((hasDerivAt_id x).pow 2) using 1
  · rfl
  · norm_num

private theorem hasDerivAt_sqrt_hermiteOscillatorGap (n : ℕ) (x : ℝ)
    (hx : 0 < hermiteOscillatorGap n x) :
    HasDerivAt (fun y => Real.sqrt (hermiteOscillatorGap n y))
      (-x/Real.sqrt (hermiteOscillatorGap n x)) x := by
  have h := (Real.hasDerivAt_sqrt hx.ne').comp x (hasDerivAt_hermiteOscillatorGap n x)
  convert h using 1
  · rfl
  · field_simp [(Real.sqrt_pos.2 hx).ne']
    <;> ring

private theorem hasDerivAt_hermiteOscillatorEnergy_aux (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteOscillatorEnergy n) (-(2*x*hermiteFunction n x^2)) x := by
  have hu := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have hv := hasDerivAt_deriv_hermiteFunction n x
  convert (hv.pow 2).add ((hasDerivAt_hermiteOscillatorGap n x).mul (hu.pow 2)) using 1
  · rfl
  · unfold hermiteOscillatorGap
    norm_num [Pi.pow_apply]
    ring

private theorem hasDerivAt_hermiteNormalizedEnergy (n : ℕ) (x : ℝ)
    (hx : 0 < hermiteOscillatorGap n x) :
    HasDerivAt (hermiteNormalizedEnergy n)
      (hermiteEnergyCorrection n x*(deriv (hermiteFunction n) x^2-
        hermiteOscillatorGap n x*hermiteFunction n x^2)) x := by
  let q := hermiteOscillatorGap n x
  let p := Real.sqrt q
  let u := hermiteFunction n x
  let v := deriv (hermiteFunction n) x
  have hp : 0 < p := Real.sqrt_pos.2 hx
  have hSq : p^2 = q := Real.sq_sqrt hx.le
  have h := (hasDerivAt_hermiteOscillatorEnergy_aux n x).div
    (hasDerivAt_sqrt_hermiteOscillatorGap n x hx) hp.ne'
  convert h using 1
  · rfl
  · change x/(q*p)*(v^2-q*u^2) =
      (-(2*x*u^2)*p-(v^2+q*u^2)*(-x/p))/p^2
    rw [← hSq]
    field_simp [hp.ne']
    <;> ring

private theorem hasDerivAt_hermiteEnergyCorrection (n : ℕ) (x : ℝ)
    (hx : 0 < hermiteOscillatorGap n x) :
    let q := hermiteOscillatorGap n x
    HasDerivAt (hermiteEnergyCorrection n)
      (1/(q*Real.sqrt q)+3*x^2/(q^2*Real.sqrt q)) x := by
  intro q
  let p := Real.sqrt q
  have hp : 0 < p := Real.sqrt_pos.2 hx
  have hq : 0 < q := hx
  have hSq : p^2 = q := Real.sq_sqrt hq.le
  have h := (hasDerivAt_id x).div ((hasDerivAt_hermiteOscillatorGap n x).mul
    (hasDerivAt_sqrt_hermiteOscillatorGap n x hx)) (mul_ne_zero hq.ne' hp.ne')
  convert h using 1
  · rfl
  · change 1/(q*p)+3*x^2/(q^2*p) =
      (1*(q*p)-x*((-2*x)*p+q*(-x/p)))/(q*p)^2
    rw [← hSq]
    field_simp [hp.ne']
    <;> ring

private theorem abs_hermiteFunction_mul_deriv_le_half_normalized (n : ℕ) {x : ℝ}
    (hx : 0 < hermiteOscillatorGap n x) :
    |hermiteFunction n x*deriv (hermiteFunction n) x| ≤ hermiteNormalizedEnergy n x/2 := by
  let q := hermiteOscillatorGap n x
  let p := Real.sqrt q
  let u := hermiteFunction n x
  let v := deriv (hermiteFunction n) x
  have hp : 0 < p := Real.sqrt_pos.2 hx
  have hSq : p^2 = q := Real.sq_sqrt hx.le
  change |u*v| ≤ (v^2+q*u^2)/p/2
  rw [div_div,abs_mul]
  apply (le_div_iff₀ (mul_pos hp (by norm_num))).2
  have h := sq_nonneg (p*|u|-|v|)
  rw [← hSq,← sq_abs u,← sq_abs v]
  nlinarith only [h]

/-- The normalized oscillator energy differs from its central value by at
most the accumulated relative frequency change. -/
theorem abs_hermiteNormalizedEnergy_sub_center_le (n : ℕ) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx : 0 < hermiteOscillatorGap n x)
    (hSmall : x/(hermiteOscillatorGap n x*Real.sqrt (hermiteOscillatorGap n x)) ≤ 1/2) :
    |hermiteNormalizedEnergy n x-hermiteNormalizedEnergy n 0| ≤
      2*hermiteNormalizedEnergy n 0*
        (x/(hermiteOscillatorGap n x*Real.sqrt (hermiteOscillatorGap n x))) := by
  let q := hermiteOscillatorGap n
  let B := hermiteEnergyCorrection n
  let E := hermiteNormalizedEnergy n
  let G := fun y => hermiteFunction n y*deriv (hermiteFunction n) y
  let F := fun y => E y-B y*G y
  let K := Icc 0 x
  have hq (y : ℝ) (hy : y ∈ K) : 0 < q y := by
    have h := pow_le_pow_left₀ hy.1 hy.2 2
    change 0 < (2*(n : ℝ)+1)-y^2
    unfold hermiteOscillatorGap at hx
    linarith only [h,hx]
  let B' := fun y => 1/(q y*Real.sqrt (q y))+3*y^2/((q y)^2*Real.sqrt (q y))
  have hB (y : ℝ) (hy : y ∈ K) : HasDerivAt B (B' y) y :=
    hasDerivAt_hermiteEnergyCorrection n y (hq y hy)
  have hB' (y : ℝ) (hy : y ∈ K) : 0 ≤ B' y := by
    have h₁ := (hq y hy).le
    have h₂ := Real.sqrt_nonneg (q y)
    unfold B'
    positivity
  have hE (y : ℝ) (hy : y ∈ K) :
      HasDerivAt E (B y*(deriv (hermiteFunction n) y^2-q y*hermiteFunction n y^2)) y :=
    hasDerivAt_hermiteNormalizedEnergy n y (hq y hy)
  have hG (y : ℝ) :
      HasDerivAt G (deriv (hermiteFunction n) y^2-q y*hermiteFunction n y^2) y := by
    have hd := ((hasDerivAt_hermiteFunction n y).differentiableAt.hasDerivAt).mul
      (hasDerivAt_deriv_hermiteFunction n y)
    convert hd using 1
    unfold q hermiteOscillatorGap
    ring
  have hF (y : ℝ) (hy : y ∈ K) : HasDerivAt F (-(B' y*G y)) y := by
    convert (hE y hy).sub ((hB y hy).mul (hG y)) using 1
    ring
  have hEc : ContinuousOn E K := fun y hy => (hE y hy).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B K := fun y hy => (hB y hy).continuousAt.continuousWithinAt
  have hFc : ContinuousOn F K := fun y hy => (hF y hy).continuousAt.continuousWithinAt
  have hzero : (0 : ℝ) ∈ K := ⟨le_rfl,hx₀⟩
  have hxx : x ∈ K := ⟨hx₀,le_rfl⟩
  obtain ⟨y₀,hy₀,hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_isMaxOn ⟨0,hzero⟩ hEc
  let M := E y₀
  have hGmax (y : ℝ) (hy : y ∈ K) : |G y| ≤ M/2 :=
    (abs_hermiteFunction_mul_deriv_le_half_normalized n (hq y hy)).trans
      (div_le_div_of_nonneg_right (hmax hy) (by norm_num))
  have hM : 0 ≤ M := by
    have h := hGmax _ hy₀
    linarith only [h,abs_nonneg (G y₀)]
  have hBM : MonotoneOn B K := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hBc
    · intro y hy
      exact (hB y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hB y (interior_subset hy)).deriv]
      exact hB' y (interior_subset hy)
  have hL : MonotoneOn (fun y => (M/2)*B y+F y) K := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((hBc.const_mul _).add hFc)
    · intro y hy
      exact (((hB y (interior_subset hy)).const_mul (M/2)).add
         (hF y (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(((hB y (interior_subset hy)).const_mul (M/2)).add (hF y (interior_subset hy))).deriv]
      have h := (abs_le.mp (hGmax y (interior_subset hy))).2
      have he : (M/2)*B' y+-(B' y*G y) = B' y*(M/2-G y) := by ring
      rw [he]
      exact mul_nonneg (hB' y (interior_subset hy)) (sub_nonneg.mpr h)
  have hU : MonotoneOn (fun y => (M/2)*B y-F y) K := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((hBc.const_mul _).sub hFc)
    · intro y hy
      exact (((hB y (interior_subset hy)).const_mul (M/2)).sub
        (hF y (interior_subset hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(((hB y (interior_subset hy)).const_mul (M/2)).sub (hF y (interior_subset hy))).deriv]
      have h := (abs_le.mp (hGmax y (interior_subset hy))).1
      have he : (M/2)*B' y-(-(B' y*G y)) = B' y*(M/2+G y) := by ring
      rw [he]
      exact mul_nonneg (hB' y (interior_subset hy)) (by linarith only [h])
  have hBzero : B 0 = 0 := by simp [B,hermiteEnergyCorrection]
  have hFzero : F 0 = E 0 := by dsimp only [F]; rw [hBzero,zero_mul,sub_zero]
  have hErr (y : ℝ) (hy : y ∈ K) : |E y-E 0| ≤ M*B y := by
    have hLower := hL hzero hy hy.1
    have hUpper := hU hzero hy hy.1
    simp only [hBzero,hFzero,mul_zero,zero_add,zero_sub] at hLower hUpper
    have hFabs : |F y-E 0| ≤ (M/2)*B y :=
      abs_le.mpr ⟨by linarith only [hLower],by linarith only [hUpper]⟩
    have hBy : 0 ≤ B y := hBzero ▸ hBM hzero hy hy.1
    have hEeq : E y-E 0 = (F y-E 0)+B y*G y := by unfold F; ring
    rw [hEeq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hBy]
    linarith only [hFabs,mul_le_mul_of_nonneg_left (hGmax y hy) hBy]
  have hyB : B y₀ ≤ B x := hBM hy₀ hxx hy₀.2
  have hMB : M*B y₀ ≤ M/2 := by
    have h := mul_le_mul_of_nonneg_left (hyB.trans hSmall) hM
    linarith only [h]
  have hSup : M ≤ 2*E 0 := by
    have h := (abs_le.mp (hErr y₀ hy₀)).2
    change M-E 0 ≤ M*B y₀ at h
    linarith only [h,hMB]
  exact (hErr x hxx).trans
    (mul_le_mul_of_nonneg_right hSup (hBzero ▸ hBM hzero hxx hx₀))

end LevyProbe
