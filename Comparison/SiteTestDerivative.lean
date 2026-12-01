module

public import Comparison.SiteDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Basic

/-! Uniform derivatives of a multivariable comparison test along one site. -/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace LevyProbe

/-- `Proofm1`: all projected resolvent coordinates are evaluated at the
same real increment to the selected site. -/
def projectedSiteCoordinates {n m : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (s : ℝ) : Fin m → ℝ :=
  fun a =>
    let v := resolventEntry (addAtSite x k s) (i a) (j a) (E a) (η a)
    if proj a then v.im else v.re

/-- `sqf`: the projected one-site path is smooth in its real increment. -/
theorem contDiff_projectedSiteCoordinates {n m : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hη : ∀ a, η a ≠ 0) : ContDiff ℝ ∞ (projectedSiteCoordinates x k E η proj i j) := by
  apply contDiff_pi.2
  intro a
  have hr := contDiff_resolventEntry_addAtSite x k (i a) (j a) (E a) (η a) (hη a)
  by_cases h : proj a
  · simpa [projectedSiteCoordinates, h, Function.comp_def] using Complex.imCLM.contDiff.comp hr
  · simpa [projectedSiteCoordinates, h, Function.comp_def] using Complex.reCLM.contDiff.comp hr

private theorem iteratedDeriv_linear_comp {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {f : ℝ → X} {d : ℕ} (hf : ContDiff ℝ d f) (s : ℝ) :
    iteratedDeriv d (L ∘ f) s = L (iteratedDeriv d f s) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  rfl

/-- `Proofm1`: every derivative of the projected path has the same scalar
factorial bound as the corresponding resolvent entries. -/
theorem norm_iteratedDeriv_projectedSiteCoordinates_le {n m : ℕ} (x : UpperEntries n)
    (k : UpperIndex n) (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hη : ∀ a, η a ≠ 0) (d : ℕ) (s : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ a u v, ‖resolventEntry (addAtSite x k s) u v (E a) (η a)‖ ≤ B) :
    ‖iteratedDeriv d (projectedSiteCoordinates x k E η proj i j) s‖ ≤
      (d.factorial : ℝ) * (2*B)^d * B := by
  let f := projectedSiteCoordinates x k E η proj i j
  have hf : ContDiff ℝ d f := (contDiff_infty.mp
    (contDiff_projectedSiteCoordinates x k E η proj i j hη)) d
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (d.factorial : ℝ) * (2 * B)^d * B)).2
  intro a
  let eval : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have heval := iteratedDeriv_linear_comp eval hf s
  change ‖eval (iteratedDeriv d f s)‖ ≤ _
  rw [← heval]
  let r (u : ℝ) := resolventEntry (addAtSite x k u) (i a) (j a) (E a) (η a)
  have hr : ContDiff ℝ d r := contDiff_infty.mp
    (contDiff_resolventEntry_addAtSite x k (i a) (j a) (E a) (η a) (hη a)) d
  have hb := norm_iteratedDeriv_resolventEntry_addAtSite_le x k (i a) (j a) (E a) (η a)
    (hη a) d s hB (hG a)
  by_cases hp : proj a
  · have hfun : eval ∘ f = Complex.imCLM ∘ r := by
      funext t
      simp [eval, f, projectedSiteCoordinates, r, hp]
    rw [hfun, iteratedDeriv_linear_comp _ hr]
    exact (Complex.abs_im_le_norm (iteratedDeriv d r s)).trans hb
  · have hfun : eval ∘ f = Complex.reCLM ∘ r := by
      funext t
      simp [eval, f, projectedSiteCoordinates, r, hp]
    rw [hfun, iteratedDeriv_linear_comp _ hr]
    exact (Complex.abs_re_le_norm (iteratedDeriv d r s)).trans hb

/-- `Proofm1`: the smooth test derivative only loses a fixed polynomial in a
uniform resolvent entry bound. -/
theorem norm_iteratedDeriv_siteTest_le {n m : ℕ} (x : UpperEntries n)
    (k : UpperIndex n) (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hη : ∀ a, η a ≠ 0) (d : ℕ) (s : ℝ) {B L : ℝ} (hB : 1 ≤ B)
    (hG : ∀ a u v, ‖resolventEntry (addAtSite x k s) u v (E a) (η a)‖ ≤ B)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ d F)
    (hTest : ∀ p ≤ d, ‖iteratedFDeriv ℝ p F (projectedSiteCoordinates x k E η proj i j s)‖ ≤ L) :
    ‖iteratedDeriv d (F ∘ projectedSiteCoordinates x k E η proj i j) s‖ ≤
      (d.factorial : ℝ) * L * (2 * (d.factorial : ℝ) * B^2)^d := by
  let f := projectedSiteCoordinates x k E η proj i j
  have hf : ContDiff ℝ d f :=
    contDiff_infty.mp (contDiff_projectedSiteCoordinates x k E η proj i j hη) d
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply norm_iteratedFDeriv_comp_le hF hf (n := d) le_rfl s hTest
  intro p hp hp'
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hb := norm_iteratedDeriv_projectedSiteCoordinates_le x k E η proj i j hη p s
    (zero_le_one.trans hB) hG
  have hd₀ : 1 ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hpd : (p.factorial : ℝ) ≤ (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hp'
  have hpB : B ≤ B^p := by simpa only [pow_one] using pow_le_pow_right₀ hB hp
  have hpD : (d.factorial : ℝ) ≤ (d.factorial : ℝ)^p := by
    simpa only [pow_one] using pow_le_pow_right₀ hd₀ hp
  calc
    _ ≤ (p.factorial : ℝ) * (2*B)^p * B := hb
    _ ≤ (d.factorial : ℝ)^p * (2*B)^p * B^p := by
      gcongr
      exact hpd.trans hpD
    _ = ((d.factorial : ℝ) * (2*B) * B)^p := by simp only [mul_pow]
    _ = _ := by congr 1; ring

end LevyProbe
