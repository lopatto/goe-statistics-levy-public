module

public import Limiting.Sector
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Geometry of the sectors used to identify the physical branch in `psi`. -/

@[expose] public section

noncomputable section

open Set
open scoped Real Topology

namespace LevyProbe

/-- `psi`: the open sector with zero vertex removed. -/
def sectorInterior (p : ℝ) (w : ℂ) : Prop :=
  0 < w.re ∧ |w.arg| < Real.pi * p / 2

theorem sector_iff_abs_arg_le {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (w : ℂ) :
    sector p w ↔ |w.arg| ≤ Real.pi * p / 2 := by
  constructor
  · rintro ⟨r, θ, hr, hθ, rfl⟩
    rcases hr.eq_or_lt with rfl | hr
    · simpa using (show 0 ≤ Real.pi * p / 2 by positivity)
    · rw [Complex.arg_real_mul _ hr, mul_comm Complex.I, Complex.arg_exp_mul_I]
      have hθπ : θ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
        have h : |θ| ≤ Real.pi / 2 := hθ.trans (by nlinarith [Real.pi_pos])
        rcases abs_le.mp h with ⟨h₁, h₂⟩
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [(toIocMod_eq_self Real.two_pi_pos).mpr hθπ]
      exact hθ
  · intro hw
    refine ⟨‖w‖, w.arg, norm_nonneg _, hw, ?_⟩
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

theorem sectorInterior_sector {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {w : ℂ} (hw : sectorInterior p w) : sector p w :=
  (sector_iff_abs_arg_le hp hp₁ w).mpr hw.2.le

private theorem tan_abs_arg {w : ℂ} (hw : 0 < w.re) :
    Real.tan |w.arg| = |w.im| / w.re := by
  have hθ : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw)
  have hnonneg : 0 ≤ Real.tan |w.arg| :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (abs_nonneg _) hθ.le
  have hEq : Real.tan |w.arg| = |Real.tan w.arg| := by
    rcases le_total 0 w.arg with h | h
    · rw [abs_of_nonneg h] at hnonneg ⊢
      exact (abs_of_nonneg hnonneg).symm
    · rw [abs_of_nonpos h, Real.tan_neg] at hnonneg ⊢
      exact (abs_of_nonpos (neg_nonneg.mp hnonneg)).symm
  rw [hEq, Complex.tan_arg, abs_div, abs_of_pos hw]

private theorem arg_le_iff_im_le {M : ℝ} (hM : 0 < M) (hM₂ : M < Real.pi / 2)
    {w : ℂ} (hw : 0 < w.re) : |w.arg| ≤ M ↔ |w.im| ≤ Real.tan M * w.re := by
  have hθ : |w.arg| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg w.arg, Real.pi_pos],
      Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw)⟩
  have hM' : M ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hM₂⟩
  rw [← div_le_iff₀ hw, ← tan_abs_arg hw]
  exact (Real.strictMonoOn_tan.le_iff_le hθ hM').symm

private theorem arg_lt_iff_im_lt {M : ℝ} (hM : 0 < M) (hM₂ : M < Real.pi / 2)
    {w : ℂ} (hw : 0 < w.re) : |w.arg| < M ↔ |w.im| < Real.tan M * w.re := by
  have hθ : |w.arg| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg w.arg, Real.pi_pos],
      Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw)⟩
  have hM' : M ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hM₂⟩
  rw [← div_lt_iff₀ hw, ← tan_abs_arg hw]
  exact (Real.strictMonoOn_tan.lt_iff_lt hθ hM').symm

/-- `psi`: express the sector as linear inequalities in the Cartesian components. -/
theorem sector_iff_abs_im_le {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (w : ℂ) :
    sector p w ↔ 0 ≤ w.re ∧ |w.im| ≤ Real.tan (Real.pi * p / 2) * w.re := by
  have hM : 0 < Real.pi * p / 2 := by positivity
  have hM₂ : Real.pi * p / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  rw [sector_iff_abs_arg_le hp.le hp₁.le]
  by_cases hw₀ : w = 0
  · subst w
    simp [hM.le]
  constructor
  · intro h
    have hre : 0 < w.re := ((Complex.abs_arg_lt_pi_div_two_iff.mp (h.trans_lt hM₂)).resolve_right hw₀)
    exact ⟨hre.le, (arg_le_iff_im_le hM hM₂ hre).mp h⟩
  · rintro ⟨h, him⟩
    rcases h.eq_or_lt with hre | hre
    · have him₀ : w.im = 0 := abs_eq_zero.mp (le_antisymm (by simpa [← hre] using him) (abs_nonneg _))
      exact (hw₀ (Complex.ext (by simpa using hre.symm) (by simpa using him₀))).elim
    · exact (arg_le_iff_im_le hM hM₂ hre).mpr him

/-- `psi`: strict sector membership in Cartesian form is preserved by averaging. -/
theorem sectorInterior_iff_abs_im_lt {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) (w : ℂ) :
    sectorInterior p w ↔ 0 < w.re ∧ |w.im| < Real.tan (Real.pi * p / 2) * w.re := by
  have hM : 0 < Real.pi * p / 2 := by positivity
  have hM₂ : Real.pi * p / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  unfold sectorInterior
  exact and_congr_right (fun h => arg_lt_iff_im_lt hM hM₂ h)

/-- `psi`: the power taking the closed sector to the closed right half-plane. -/
theorem re_cpow_inv_nonneg {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) {w : ℂ}
    (hw : sector p w) : 0 ≤ (w ^ ((p⁻¹ : ℝ) : ℂ)).re := by
  have harg := (sector_iff_abs_arg_le hp.le hp₁ w).mp hw
  have hangle : |w.arg * p⁻¹| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_iff₀ hp]
    nlinarith
  rw [Complex.cpow_ofReal_re]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.cos_nonneg_of_mem_Icc (abs_le.mp hangle))

private theorem arg_cpow_real {w : ℂ} (hw : w ≠ 0) {r : ℝ}
    (hangle : w.arg * r ∈ Ioc (-Real.pi) Real.pi) :
    (w ^ (r : ℂ)).arg = w.arg * r := by
  rw [Complex.cpow_ofReal, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_mul_cos_add_sin_mul_I
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _) hangle]

private theorem sectorInterior_cpow_abs {p r : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hr : |r| = p) {w : ℂ} (hw : 0 < w.re) : sectorInterior p (w ^ (r : ℂ)) := by
  have hθ := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw)
  have hangle : |w.arg * r| < Real.pi * p / 2 := by
    rw [abs_mul, hr]
    nlinarith [mul_lt_mul_of_pos_right hθ hp]
  have hangle' : |w.arg * r| < Real.pi / 2 := hangle.trans (by nlinarith [Real.pi_pos])
  have hnz : w ≠ 0 := by
    intro h
    simp [h] at hw
  have harg : (w ^ (r : ℂ)).arg = w.arg * r := by
    apply arg_cpow_real hnz
    rcases abs_lt.mp hangle' with ⟨h₁, h₂⟩
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨?_, by rwa [harg]⟩
  rw [Complex.cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hnz) _)
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hangle'))

/-- `psi`: negative fractional powers of right-half-plane points lie strictly inside the sector. -/
theorem sectorInterior_cpow_neg {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {w : ℂ}
    (hw : 0 < w.re) : sectorInterior p (w ^ ((-p : ℝ) : ℂ)) :=
  sectorInterior_cpow_abs hp hp₁ (by simp [abs_of_pos hp]) hw

/-- The negative fractional power takes the closed right half-plane into the closed sector. -/
theorem sector_cpow_neg {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {w : ℂ}
    (hw : 0 ≤ w.re) : sector p (w ^ ((-p : ℝ) : ℂ)) := by
  apply (sector_iff_abs_arg_le hp.le hp₁.le _).mpr
  by_cases hw₀ : w = 0
  · have hpnz : ((-p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hp.ne'
    rw [hw₀, Complex.zero_cpow hpnz, Complex.arg_zero, abs_zero]
    positivity
  have hθ := Complex.abs_arg_le_pi_div_two_iff.mpr hw
  have hangle : |w.arg * (-p)| ≤ Real.pi * p / 2 := by
    rw [abs_mul, abs_neg, abs_of_pos hp]
    nlinarith [mul_le_mul_of_nonneg_right hθ hp.le]
  have hangle' : |w.arg * (-p)| < Real.pi :=
    hangle.trans_lt (by nlinarith [Real.pi_pos])
  have harg : (w ^ ((-p : ℝ) : ℂ)).arg = w.arg * (-p) := by
    apply arg_cpow_real hw₀
    exact ⟨(abs_lt.mp hangle').1, (abs_lt.mp hangle').2.le⟩
  rwa [harg]

/-- `psi`: the principal positive power maps the right half-plane into the open sector. -/
theorem sectorInterior_cpow_pos {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {w : ℂ}
    (hw : 0 < w.re) : sectorInterior p (w ^ (p : ℂ)) :=
  sectorInterior_cpow_abs hp hp₁ (abs_of_pos hp) hw

/-- `psi`: the sector change of variables recovers the original principal power. -/
theorem cpow_inv_cpow_eq {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) {w : ℂ}
    (hw : sector p w) : (w ^ ((p⁻¹ : ℝ) : ℂ)) ^ (p : ℂ) = w := by
  by_cases hw₀ : w = 0
  · have hpinv : ((p⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hp.ne'
    have hpnz : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [hw₀, Complex.zero_cpow hpinv, Complex.zero_cpow hpnz]
  have harg := (sector_iff_abs_arg_le hp.le hp₁ w).mp hw
  have hangle : |w.arg * p⁻¹| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_iff₀ hp]
    nlinarith
  have him : (Complex.log w * ((p⁻¹ : ℝ) : ℂ)).im = w.arg * p⁻¹ := by
    simp [Complex.mul_im, Complex.log_im]
  have hl : -Real.pi < (Complex.log w * ((p⁻¹ : ℝ) : ℂ)).im := by
    rw [him]
    linarith [(abs_le.mp hangle).1, Real.pi_pos]
  have hu : (Complex.log w * ((p⁻¹ : ℝ) : ℂ)).im ≤ Real.pi := by
    rw [him]
    linarith [(abs_le.mp hangle).2, Real.pi_pos]
  rw [← Complex.cpow_mul _ hl hu, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne',
    Complex.ofReal_one, Complex.cpow_one]

theorem re_cpow_inv_pos {p : ℝ} (hp : 0 < p) {w : ℂ}
    (hw : sectorInterior p w) : 0 < (w ^ ((p⁻¹ : ℝ) : ℂ)).re := by
  have hangle : |w.arg * p⁻¹| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_lt_iff₀ hp]
    nlinarith [hw.2]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro h
    have hpos := hw.1
    simp [h] at hpos)
  rw [Complex.cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos hn _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hangle))

theorem cpow_cpow_inv_eq {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {w : ℂ}
    (hw : 0 < w.re) : (w ^ (p : ℂ)) ^ ((p⁻¹ : ℝ) : ℂ) = w := by
  have hθ := Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw)
  have hangle : |w.arg * p| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hp]
    calc
      _ ≤ |w.arg| := mul_le_of_le_one_right (abs_nonneg _) hp₁.le
      _ < _ := hθ
  have him : (Complex.log w * (p : ℂ)).im = w.arg * p := by
    simp [Complex.mul_im, Complex.log_im]
  have hl : -Real.pi < (Complex.log w * (p : ℂ)).im := by
    rw [him]
    linarith [(abs_lt.mp hangle).1, Real.pi_pos]
  have hu : (Complex.log w * (p : ℂ)).im ≤ Real.pi := by
    rw [him]
    linarith [(abs_lt.mp hangle).2, Real.pi_pos]
  rw [← Complex.cpow_mul _ hl hu, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne',
    Complex.ofReal_one, Complex.cpow_one]

/-- `psi`: the sector is closed and convex, including its vertex. -/
theorem isClosed_sector {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    IsClosed {w | sector p w} := by
  rw [show {w | sector p w} =
    {w : ℂ | 0 ≤ w.re} ∩ {w : ℂ | |w.im| ≤ Real.tan (Real.pi * p / 2) * w.re} from
    Set.ext (sector_iff_abs_im_le hp hp₁)]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))

theorem convex_sector {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    Convex ℝ {w | sector p w} := by
  intro x hx y hy a b ha hb _
  change sector p x at hx
  change sector p y at hy
  change sector p (a • x + b • y)
  rw [sector_iff_abs_im_le hp hp₁] at hx hy ⊢
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
  calc
    _ ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]

theorem isOpen_sectorInterior {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    IsOpen {w | sectorInterior p w} := by
  rw [show {w | sectorInterior p w} =
    {w : ℂ | 0 < w.re} ∩ {w : ℂ | |w.im| < Real.tan (Real.pi * p / 2) * w.re} from
    Set.ext (sectorInterior_iff_abs_im_lt hp hp₁)]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))

end LevyProbe
