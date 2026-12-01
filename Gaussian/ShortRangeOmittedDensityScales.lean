module

public import Gaussian.ShortRangeOmittedBoundary

/-! Equal quantile mass and local density regularity give the exact inner-window scale. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace LevyProbe

theorem intervalIntegral_shortRangeDensity_bounds {a b c C : ℝ} (hab : a ≤ b)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc a b))
    (hLo : ∀ x ∈ Icc a b, c ≤ ρ x) (hHi : ∀ x ∈ Icc a b, ρ x ≤ C) :
    c*(b-a) ≤ (∫ x in a..b, ρ x) ∧ (∫ x in a..b, ρ x) ≤ C*(b-a) := by
  have hi : IntervalIntegrable ρ volume a b := hρ.intervalIntegrable_of_Icc hab
  have hl := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c) volume a b) hi hLo
  have hu := intervalIntegral.integral_mono_on hab hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume a b) hHi
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) c] at hl
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) C] at hu
  exact ⟨hl,hu⟩

private theorem abs_intervalIntegral_sub_shortRangeDensity_center_le
    {a b E K L : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc a b)) (hSpan : ∀ x ∈ Icc a b, |x-E| ≤ L)
    (hMod : ∀ x ∈ Icc a b, |ρ x-ρ E| ≤ K*|x-E|) :
    |(∫ x in a..b, ρ x)-ρ E*(b-a)| ≤ K*L*(b-a) := by
  have hρInt : IntervalIntegrable ρ volume a b := hρ.intervalIntegrable_of_Icc hab
  have hConst : IntervalIntegrable (fun _ : ℝ => ρ E) volume a b := intervalIntegrable_const
  have hEq : (∫ x in a..b, ρ x)-ρ E*(b-a) = ∫ x in a..b, ρ x-ρ E := by
    rw [intervalIntegral.integral_sub hρInt hConst,intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)]
  rw [hEq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x : ℝ => ρ x-ρ E) (a:=a) (b:=b) (C:=K*L) (fun x hx => by
      rw [uIoc_of_le hab] at hx
      rw [Real.norm_eq_abs]
      exact (hMod x (Ioc_subset_Icc_self hx)).trans
        (mul_le_mul_of_nonneg_left (hSpan x (Ioc_subset_Icc_self hx)) hK))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hab)] using h

/-- Equal amounts of mass on the left and right force the two radii to be nearly equal.
The estimate uses only the first spatial modulus of the density. -/
theorem shortRange_density_imbalance_of_equal_mass {L R K : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hK : 0 ≤ K) (E : ℝ)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (E-L) (E+R))) (hρE : 0 ≤ ρ E)
    (hMod : ∀ x ∈ Icc (E-L) (E+R), |ρ x-ρ E| ≤ K*|x-E|)
    (hMass : (∫ x in E-L..E, ρ x) = ∫ x in E..E+R, ρ x) :
    ρ E*|L-R| ≤ K*(L^2+R^2) := by
  have hLe : E-L ≤ E := sub_le_self E hL.le
  have hRi : E ≤ E+R := le_add_of_nonneg_right hR.le
  have hSub₁ : Icc (E-L) E ⊆ Icc (E-L) (E+R) := Icc_subset_Icc_right hRi
  have hSub₂ : Icc E (E+R) ⊆ Icc (E-L) (E+R) := Icc_subset_Icc_left hLe
  have hSpan₁ (x : ℝ) (hx : x ∈ Icc (E-L) E) : |x-E| ≤ L := by
    rw [abs_of_nonpos (sub_nonpos.2 hx.2)]
    linarith only [hx.1]
  have hSpan₂ (x : ℝ) (hx : x ∈ Icc E (E+R)) : |x-E| ≤ R := by
    rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
    linarith only [hx.2]
  have h₁ := abs_intervalIntegral_sub_shortRangeDensity_center_le hLe hK (hρ.mono hSub₁)
    hSpan₁ (fun x hx => hMod x (hSub₁ hx))
  have h₂ := abs_intervalIntegral_sub_shortRangeDensity_center_le hRi hK (hρ.mono hSub₂)
    hSpan₂ (fun x hx => hMod x (hSub₂ hx))
  rw [show E-(E-L) = L by ring,hMass] at h₁
  rw [show E+R-E = R by ring] at h₂
  let M := ∫ x in E..E+R, ρ x
  change |M-ρ E*L| ≤ K*L*L at h₁
  change |M-ρ E*R| ≤ K*R*R at h₂
  calc
    _ = |(M-ρ E*R)-(M-ρ E*L)| := by
      rw [show (M-ρ E*R)-(M-ρ E*L) = ρ E*(L-R) by ring,abs_mul,abs_of_nonneg hρE]
    _ ≤ |M-ρ E*R|+|M-ρ E*L| := abs_sub ..
    _ ≤ K*R*R+K*L*L := add_le_add h₂ h₁
    _ = _ := by ring

/-- For equal masses and density between `c` and `C`, the larger radius is at most
`C/c` times the smaller one. -/
theorem shortRange_max_radius_le_min_of_equal_mass {L R c C : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hc : 0 < c) (E : ℝ)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (E-L) (E+R)))
    (hLow : ∀ x ∈ Icc (E-L) (E+R), c ≤ ρ x)
    (hHigh : ∀ x ∈ Icc (E-L) (E+R), ρ x ≤ C)
    (hMass : (∫ x in E-L..E, ρ x) = ∫ x in E..E+R, ρ x) :
    max L R ≤ (C/c)*min L R := by
  have hLe : E-L ≤ E := sub_le_self E hL.le
  have hRi : E ≤ E+R := le_add_of_nonneg_right hR.le
  have hSub₁ : Icc (E-L) E ⊆ Icc (E-L) (E+R) := Icc_subset_Icc_right hRi
  have hSub₂ : Icc E (E+R) ⊆ Icc (E-L) (E+R) := Icc_subset_Icc_left hLe
  have h₁ := intervalIntegral_shortRangeDensity_bounds hLe (hρ.mono hSub₁)
    (fun x hx => hLow x (hSub₁ hx)) (fun x hx => hHigh x (hSub₁ hx))
  have h₂ := intervalIntegral_shortRangeDensity_bounds hRi (hρ.mono hSub₂)
    (fun x hx => hLow x (hSub₂ hx)) (fun x hx => hHigh x (hSub₂ hx))
  rw [show E-(E-L) = L by ring,hMass] at h₁
  rw [show E+R-E = R by ring] at h₂
  rcases le_total L R with h | h
  · rw [max_eq_right h,min_eq_left h,div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).2
    rw [mul_comm R c]
    exact h₂.1.trans h₁.2
  · rw [max_eq_left h,min_eq_right h,div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).2
    rw [mul_comm L c]
    exact h₁.1.trans h₂.2

/-- LSY (3.59)–(3.60) with the original quantile mass `k/N` on each side. A density
modulus `D/t₀` gives an omitted-window real-boundary error of order `k/(N*t₀)`. -/
theorem abs_shortRangeBoundary_re_add_tail_le_at_quantile_scale
    (μ : Measure ℝ) [IsFiniteMeasure μ] {L R c C D t₀ k N : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hc : 0 < c) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (ht : 0 < t₀)
    (E : ℝ) {ρ : ℝ → ℝ} (hρMeas : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x)
    (hρCont : ContinuousOn ρ (Icc (E-L) (E+R)))
    (hLow : ∀ x ∈ Icc (E-L) (E+R), c ≤ ρ x)
    (hHigh : ∀ x ∈ Icc (E-L) (E+R), ρ x ≤ C)
    (hρRep : μ.restrict (Icc (E-L) (E+R)) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Icc (E-L) (E+R)))
    (hMod : ∀ x ∈ Icc (E-L) (E+R), |ρ x-ρ E| ≤ (D/t₀)*|x-E|)
    (hMass₁ : (∫ x in E-L..E, ρ x) = k/N)
    (hMass₂ : (∫ x in E..E+R, ρ x) = k/N) {m : ℝ}
    (hBoundary : Tendsto (fun η : ℝ => (spectralMeasureStieltjes μ
      ((E:ℂ)+(η:ℂ)*Complex.I)).re) (𝓝[>] 0) (𝓝 m)) :
    |m+(∫ x in (Icc (E-L) (E+R))ᶜ, (E-x)⁻¹ ∂μ)| ≤
      (2*D*(1+C/c)/c)*(k/(N*t₀)) := by
  let K := D/t₀
  have hk : 0 ≤ K := div_nonneg hD ht.le
  have hBound := abs_shortRangeBoundary_re_add_tail_le_of_density μ hL hR hk E hρMeas hρPos
    hρCont hρRep hMod hBoundary
  have hMass := hMass₁.trans hMass₂.symm
  have hImb := shortRange_density_imbalance_of_equal_mass hL hR hk E hρCont (hρPos E) hMod hMass
  have hRat := shortRange_max_radius_le_min_of_equal_mass hL hR hc E hρCont hLow hHigh hMass
  have hRad : L^2+R^2 ≤ max L R*(L+R) := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left L R) hL.le
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right L R) hR.le
    nlinarith only [h₁,h₂]
  have hDen : 0 < min L R := lt_min hL hR
  have hI : ρ E*(|L-R|/min L R) ≤ K*(C/c)*(L+R) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).2
    calc
      _ ≤ K*(L^2+R^2) := hImb
      _ ≤ K*(max L R*(L+R)) := mul_le_mul_of_nonneg_left hRad hk
      _ ≤ K*(((C/c)*min L R)*(L+R)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hRat (add_nonneg hL.le hR.le)) hk
      _ = _ := by ring
  have hLe : E-L ≤ E := sub_le_self E hL.le
  have hRi : E ≤ E+R := le_add_of_nonneg_right hR.le
  have hSub₁ : Icc (E-L) E ⊆ Icc (E-L) (E+R) := Icc_subset_Icc_right hRi
  have hSub₂ : Icc E (E+R) ⊆ Icc (E-L) (E+R) := Icc_subset_Icc_left hLe
  have h₁ := (intervalIntegral_shortRangeDensity_bounds hLe (hρCont.mono hSub₁)
    (fun x hx => hLow x (hSub₁ hx)) (fun x hx => hHigh x (hSub₁ hx))).1
  have h₂ := (intervalIntegral_shortRangeDensity_bounds hRi (hρCont.mono hSub₂)
    (fun x hx => hLow x (hSub₂ hx)) (fun x hx => hHigh x (hSub₂ hx))).1
  rw [show E-(E-L) = L by ring,hMass₁] at h₁
  rw [show E+R-E = R by ring,hMass₂] at h₂
  have hLength : L+R ≤ (2*(k/N))/c := by
    apply (le_div_iff₀ hc).2
    linarith only [h₁,h₂]
  calc
    _ ≤ K*(L+R)+ρ E*(|L-R|/min L R) := hBound
    _ ≤ K*(L+R)+K*(C/c)*(L+R) := add_le_add_right hI _
    _ = (K*(1+C/c))*(L+R) := by ring
    _ ≤ (K*(1+C/c))*((2*(k/N))/c) := mul_le_mul_of_nonneg_left hLength (by positivity)
    _ = _ := by dsimp [K]; ring

end LevyProbe
