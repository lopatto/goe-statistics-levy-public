module

public import Comparison.SiteDerivativeIntegral
import Comparison.ResolventHeight
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Fixed-parameter site derivatives used in the labeled Taylor coefficients. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace LevyProbe

private theorem measurable_deriv_of_measurable_sections {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hDiff : ∀ ω, Differentiable ℝ (f ω)) :
    Measurable (fun p : Ω × ℝ => deriv (f p.1) p.2) := by
  let δ (q : ℕ) : ℝ := ((q:ℝ)+1)⁻¹
  let g (q : ℕ) (p : Ω × ℝ) := slope (f p.1) p.2 (p.2+δ q)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hg : ∀ q, Measurable (g q) := by
    intro q
    have hshift : Measurable (fun p : Ω × ℝ => (p.1, p.2 + δ q)) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    have hDiff_m : Measurable (fun p : Ω × ℝ => p.2 + δ q - p.2) :=
      (measurable_snd.add measurable_const).sub measurable_snd
    have heq : g q = ((Function.uncurry f ∘ (fun p : Ω × ℝ => (p.1,p.2+δ q))) - Function.uncurry f) /
        (fun p : Ω × ℝ => p.2+δ q-p.2) := by
      funext p
      simp only [g, slope_def_field, Pi.div_apply, Pi.sub_apply, Function.uncurry_def, Function.comp_apply]
    rw [heq]
    exact ((hf.comp hshift).sub hf).div hDiff_m
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun p => ?_)
  have hshift : Tendsto (fun q => p.2 + δ q) atTop (𝓝[≠] p.2) := by
    rw [nhdsWithin, tendsto_inf]
    constructor
    · simpa only [add_zero] using tendsto_const_nhds.add hδ
    · apply tendsto_principal.2
      exact Filter.Eventually.of_forall fun q => by
        have hh : 0 < δ q := by dsimp [δ]; positivity
        simpa using (ne_of_gt (lt_add_of_pos_right p.2 hh))
  exact ((hDiff p.1 p.2).hasDerivAt.tendsto_slope).comp hshift

private theorem measurable_iteratedDeriv_of_measurable_sections {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (d : ℕ)
    (hDiff : ∀ ω, ContDiff ℝ d (f ω)) :
    Measurable (fun p : Ω × ℝ => iteratedDeriv d (f p.1) p.2) := by
  induction d with
  | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using hf
  | succ d ih =>
    simp_rw [iteratedDeriv_succ]
    exact measurable_deriv_of_measurable_sections
      (ih fun ω => (hDiff ω).of_le (Nat.cast_le.mpr d.le_succ))
      (fun ω => (hDiff ω).differentiable_iteratedDeriv' d)

/-- All finite site derivatives are measurable jointly in the base array and increment. -/
theorem measurable_iteratedDeriv_siteTest_at_parameter {n m : ℕ} (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    (d : ℕ) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ d F) :
    Measurable (fun xr : UpperEntries n × ℝ =>
      iteratedDeriv d (F ∘ projectedSiteCoordinates xr.1 k E η proj i j) xr.2) := by
  let f (x : UpperEntries n) := F ∘ projectedSiteCoordinates x k E η proj i j
  have hf : Measurable (Function.uncurry f) :=
    (hF.continuous.comp (continuous_projectedSiteCoordinates_uncurry k E η proj i j hη)).measurable
  have hDiff (x : UpperEntries n) : ContDiff ℝ d (f x) :=
    hF.comp (contDiff_infty.mp (contDiff_projectedSiteCoordinates x k E η proj i j (fun a => (hη a).ne')) d)
  exact measurable_iteratedDeriv_of_measurable_sections hf d hDiff

/-- Translating the origin of a site path translates every scalar derivative. -/
theorem iteratedDeriv_siteTest_addAtSite {n m : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (F : (Fin m → ℝ) → ℝ) (d : ℕ) (s t : ℝ) :
    iteratedDeriv d (F ∘ projectedSiteCoordinates (addAtSite x k s) k E η proj i j) t =
      iteratedDeriv d (F ∘ projectedSiteCoordinates x k E η proj i j) (t+s) := by
  have hf : (F ∘ projectedSiteCoordinates (addAtSite x k s) k E η proj i j) =
      fun v => F (projectedSiteCoordinates x k E η proj i j (v+s)) := by
    funext v
    have ha : addAtSite (addAtSite x k s) k v = addAtSite x k (v+s) := by
      funext l
      by_cases hl : l = k
      · simp [addAtSite, hl]
        ring
      · simp [addAtSite, hl]
    apply congrArg F
    funext a
    simp only [projectedSiteCoordinates, ha]
  rw [hf]
  exact congrFun (iteratedDeriv_comp_add_const (f := F ∘ projectedSiteCoordinates x k E η proj i j) (n := d) s) t

/-- At fixed positive spectral heights, each scalar site derivative of a
smooth test is uniformly bounded over the base array and increment. -/
theorem exists_uniform_iteratedDeriv_siteTest_bound {α : ℝ} {n m : ℕ}
    (p : Cutoffs α) (law : EntryLaw α) (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    (d : ℕ) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ d F) :
    ∃ C ≥ 0, ∀ x s, ‖iteratedDeriv d (F ∘ projectedSiteCoordinates x k E η proj i j) s‖ ≤ C := by
  have hCont (q : Fin (d+1)) : Continuous (iteratedFDeriv ℝ (q:ℕ) F) :=
    hF.continuous_iteratedFDeriv (Nat.cast_le.mpr (Nat.le_of_lt_succ q.isLt))
  choose L hL hBound using fun q : Fin (d+1) =>
    exists_uniform_greenCoordinate_image_bound (n := n) p law E η proj i j hη (hCont q)
  let A := ∑ q, L q
  let B := max 1 (∑ a, (η a)⁻¹)
  have hA : 0 ≤ A := Finset.sum_nonneg fun q _ => hL q
  have hB : 1 ≤ B := le_max_left _ _
  let C := (d.factorial : ℝ) * A * (2 * (d.factorial : ℝ) * B^2)^d
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun x s => ?_⟩
  have hG (a : Fin m) (u v : Fin n) : ‖resolventEntry (addAtSite x k s) u v (E a) (η a)‖ ≤ B :=
    (norm_resolventEntry_le_inv_height _ u v (E a) (hη a)).trans
      ((Finset.single_le_sum (fun b _ => (inv_pos.mpr (hη b)).le) (Finset.mem_univ a)).trans (le_max_right _ _))
  have heq : projectedSiteCoordinates x k E η proj i j s =
      greenCoordinates p law E η proj i j 1 (addAtSite x k s, 0) := by
    funext a
    simp only [projectedSiteCoordinates, greenCoordinates, interpolate_one]
  have hTest (q : ℕ) (hq : q ≤ d) : ‖iteratedFDeriv ℝ q F (projectedSiteCoordinates x k E η proj i j s)‖ ≤ A := by
    let r : Fin (d+1) := ⟨q, Nat.lt_succ_of_le hq⟩
    rw [heq]
    exact (hBound r 1 (addAtSite x k s, 0)).trans
      (Finset.single_le_sum (fun b _ => hL b) (Finset.mem_univ r))
  exact norm_iteratedDeriv_siteTest_le x k E η proj i j (fun a => (hη a).ne') d s hB hG hF hTest

end LevyProbe
