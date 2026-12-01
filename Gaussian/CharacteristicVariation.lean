module

public import Gaussian.SubordinatePoint

/-! The physical finite Gaussian transform inherits the Stieltjes spectral modulus. -/

@[expose] public section

noncomputable section

namespace LevyProbe

private theorem sqrt_im_ratio_le {m η v : ℝ}
    (hm : 0 ≤ m) (hv : 0 < v) (hη : 0 < η) (hcap : m ≤ η⁻¹) :
    Real.sqrt (m/v) ≤ Real.sqrt (η/v)/η := by
  have hA : 0 ≤ m/v := div_nonneg hm hv.le
  have hB : 0 ≤ η/v := div_nonneg hη.le hv.le
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hη.le)).mp
  rw [Real.sq_sqrt hA,div_pow,Real.sq_sqrt hB]
  calc
    _ ≤ η⁻¹/v := div_le_div_of_nonneg_right hcap hv.le
    _ = _ := by field_simp [hη.ne',hv.ne']

/-- Two upper-half-plane solutions of the same finite Gaussian equation differ
by at most the Stieltjes increment scale, uniformly over the pole array. -/
theorem norm_scalarGaussian_sub_spectral_le {J : Type*} [Fintype J] [Nonempty J]
    (d : J → ℝ) {s : ℝ} (hs : 0 ≤ s) {z z' m m' : ℂ}
    (hz : 0 < z.im) (hz' : 0 < z'.im) (hm : 0 ≤ m.im) (hm' : 0 ≤ m'.im)
    (hFix : stieltjesVector d (z+(s : ℂ)*m) = m)
    (hFix' : stieltjesVector d (z'+(s : ℂ)*m') = m') :
    ‖m-m'‖ ≤ ‖z-z'‖/(z.im*z'.im) := by
  let w := z+(s : ℂ)*m
  let w' := z'+(s : ℂ)*m'
  let A := z.im/w.im
  let A' := z'.im/w'.im
  let B := m.im/w.im
  let B' := m'.im/w'.im
  let C := Real.sqrt B*Real.sqrt B'
  let D := Real.sqrt A*Real.sqrt A'
  let r := ‖m-m'‖
  let e := ‖z-z'‖
  have hw : w.im = z.im+s*m.im := by simp only [w,Complex.add_im,Complex.im_ofReal_mul]
  have hw' : w'.im = z'.im+s*m'.im := by simp only [w',Complex.add_im,Complex.im_ofReal_mul]
  have hv : 0 < w.im := by rw [hw]; positivity
  have hv' : 0 < w'.im := by rw [hw']; positivity
  have hA : 0 < A := div_pos hz hv
  have hA' : 0 < A' := div_pos hz' hv'
  have hB : 0 ≤ B := div_nonneg hm hv.le
  have hB' : 0 ≤ B' := div_nonneg hm' hv'.le
  have hC : 0 ≤ C := by positivity
  have hD : 0 < D := mul_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hA')
  have hSB : 0 ≤ s*B := mul_nonneg hs hB
  have hSB' : 0 ≤ s*B' := mul_nonneg hs hB'
  have hSq : s*B+A = 1 := by
    change s*(m.im/w.im)+z.im/w.im = 1
    rw [← mul_div_assoc,← add_div]
    apply (div_eq_one_iff_eq hv.ne').mpr
    rw [hw]
    ring
  have hSq' : s*B'+A' = 1 := by
    change s*(m'.im/w'.im)+z'.im/w'.im = 1
    rw [← mul_div_assoc,← add_div]
    apply (div_eq_one_iff_eq hv'.ne').mpr
    rw [hw']
    ring
  have hCS : s*C+D ≤ 1 := by
    let a := Real.sqrt (s*B)
    let b := Real.sqrt A
    let a' := Real.sqrt (s*B')
    let b' := Real.sqrt A'
    have h1 : a^2+b^2 = 1 := by
      dsimp only [a,b]
      rw [Real.sq_sqrt hSB,Real.sq_sqrt hA.le,hSq]
    have h2 : a'^2+b'^2 = 1 := by
      dsimp only [a',b']
      rw [Real.sq_sqrt hSB',Real.sq_sqrt hA'.le,hSq']
    have h12 : a*a'+b*b' ≤ 1 := by
      apply (sq_le_sq₀ (by dsimp [a,b,a',b']; positivity) zero_le_one).1
      rw [one_pow]
      calc
        _ ≤ (a^2+b^2)*(a'^2+b'^2) := by nlinarith only [sq_nonneg (a*b'-a'*b)]
        _ = 1 := by rw [h1,h2,one_mul]
    have heq : a*a' = s*C := by
      unfold a a' C
      rw [Real.sqrt_mul hs,Real.sqrt_mul hs]
      calc
        _ = (Real.sqrt s)^2*(Real.sqrt B*Real.sqrt B') := by ring
        _ = _ := by rw [Real.sq_sqrt hs]
    rw [heq] at h12
    exact h12
  have hD₁ : D ≤ 1-s*C := by linarith only [hCS]
  have hNear : r ≤ (e+s*r)*C := by
    have h := freeConv_stieltjesVector_sub_le d hv hv'
    rw [show stieltjesVector d w = m from hFix,show stieltjesVector d w' = m' from hFix'] at h
    have hwsub : ‖w-w'‖ ≤ e+s*r := by
      have he : w-w' = (z-z')+(s : ℂ)*(m-m') := by unfold w w'; ring
      rw [he]
      have h := norm_add_le (z-z') ((s : ℂ)*(m-m'))
      rwa [norm_mul,Complex.norm_of_nonneg hs] at h
    change ‖m-m'‖ ≤ ‖w-w'‖ * Real.sqrt B * Real.sqrt B' at h
    exact (by simpa only [mul_assoc,r,C] using h : r ≤ ‖w-w'‖*C).trans
      (mul_le_mul_of_nonneg_right hwsub hC)
  have hLeft : D*r ≤ C*e := by
    have h := mul_le_mul_of_nonneg_right hD₁ (norm_nonneg (m-m'))
    change D*r ≤ (1-s*C)*r at h
    nlinarith only [h,hNear]
  have hcap : m.im ≤ z.im⁻¹ := by
    calc
      _ ≤ ‖m‖ := Complex.im_le_norm _
      _ ≤ w.im⁻¹ := by rw [← hFix]; exact stieltjesVector_norm_le d hv
      _ ≤ _ := inv_anti₀ hz (by rw [hw]; exact le_add_of_nonneg_right (mul_nonneg hs hm))
  have hcap' : m'.im ≤ z'.im⁻¹ := by
    calc
      _ ≤ ‖m'‖ := Complex.im_le_norm _
      _ ≤ w'.im⁻¹ := by rw [← hFix']; exact stieltjesVector_norm_le d hv'
      _ ≤ _ := inv_anti₀ hz' (by rw [hw']; exact le_add_of_nonneg_right (mul_nonneg hs hm'))
  have hUpper : C ≤ D/(z.im*z'.im) := by
    change Real.sqrt B*Real.sqrt B' ≤ _
    calc
      _ ≤ (Real.sqrt A/z.im)*(Real.sqrt A'/z'.im) :=
        mul_le_mul (sqrt_im_ratio_le hm hv hz hcap) (sqrt_im_ratio_le hm' hv' hz' hcap')
          (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by unfold D; ring
  apply (mul_le_mul_iff_right₀ hD).mp
  change D*r ≤ D*(e/(z.im*z'.im))
  calc
    _ ≤ C*e := hLeft
    _ ≤ (D/(z.im*z'.im))*e := mul_le_mul_of_nonneg_right hUpper (norm_nonneg _)
    _ = _ := by ring

/-- The actual finite-empirical free Stieltjes transform has the usual
resolvent spectral increment bound throughout the upper half-plane. -/
theorem norm_freeStieltjes_sub_spectral_le {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s : ℝ} (hs : 0 ≤ s) (E E' η η' : ℝ) (hη : 0 < η) (hη' : 0 < η') :
    ‖freeStieltjes x s E η-freeStieltjes x s E' η'‖ ≤
      ‖((E : ℂ)+(η : ℂ)*Complex.I)-((E' : ℂ)+(η' : ℂ)*Complex.I)‖/(η*η') := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  let z' := (E' : ℂ)+(η' : ℂ)*Complex.I
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have hz' : z'.im = η' := by simp [z',Complex.mul_im]
  have hf := freeStieltjes_isSubordination hn x (E := E) hs hη
  have hf' := freeStieltjes_isSubordination hn x (E := E') hs hη'
  have h := norm_scalarGaussian_sub_spectral_le (eigenvalue x) hs (z := z) (z' := z')
    (by rwa [hz]) (by rwa [hz']) hf.1.le hf'.1.le
    (freeStieltjes_eq_stieltjesVector_subordinatePoint hn x hs hη).symm
    (freeStieltjes_eq_stieltjesVector_subordinatePoint hn x hs hη').symm
  exact (by simpa only [hz,hz'] using h)

end LevyProbe
