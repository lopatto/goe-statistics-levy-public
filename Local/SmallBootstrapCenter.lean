module

public import EntryLaw.SmallAlphaRealityContinuation
public import EntryLaw.SmallAlphaImaginaryFixedPoint
public import Local.SmallBootstrapTopEdge

/-! The imaginary-height bootstrap center can be chosen before the entry law. -/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace LevyProbe

private theorem eventually_allFiniteChoices
    {P : (n : ℕ) → Fin (n+1) → Prop}
    (h : ∀ j : (n : ℕ) → Fin (n+1), ∀ᶠ n in atTop, P n (j n)) :
    ∀ᶠ n in atTop, ∀ j, P n j := by
  classical
  by_contra hBad
  let j (n : ℕ) : Fin (n+1) := if h' : ∃ k, ¬ P n k then Classical.choose h' else 0
  have hF : ∃ᶠ n in atTop, ∃ k, ¬ P n k := by
    simpa only [not_eventually,not_forall] using hBad
  have hN : ∃ᶠ n in atTop, ¬ P n (j n) :=
    hF.mono fun n hn => by simpa only [j,dite_eq_left hn] using Classical.choose_spec hn
  exact hN (by simpa using h j)

/-- `localsmallalpha`: every sufficiently large matrix has all its expected
weighted diagonal profiles close to the common zero seed at a height chosen
independently of the entry law. The size threshold can depend on that law. -/
theorem exists_smallBootstrap_center {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : s ∈ Ioo 0 (α/2)) (p : RemovalCutoff α)
    {upper tolerance : ℝ} (hUpper : 0 < upper) (hTolerance : 0 < tolerance) :
    ∃ H, ∃ hH : 0 < H, H < upper ∧
      ∀ law : EntryLaw α, ∀ᶠ n : ℕ in atTop, ∀ j : Fin n,
        ‖smallAlphaGammaProfile hα hs.1 p law j 0 H hH -
          angularConstantProfile (angularZeroSeedValue (α/2):ℂ)‖ ≤ tolerance := by
  let f (η : ℝ) := angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*
    fixedPoint α ((η:ℂ)*Complex.I))
  let Ω₀ := angularConstantProfile (angularZeroSeedValue (α/2):ℂ)
  have hF : Tendsto f (𝓝[Ioi (0:ℝ)] 0) (𝓝 Ω₀) := tendsto_constantFixedPoint_imaginary_zero hα
  have hNear := hF.eventually (ball_mem_nhds Ω₀ (half_pos hTolerance))
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let H := min d upper / 2
  have hH : 0 < H := half_pos (lt_min hd hUpper)
  have hHd : H < d := by dsimp [H]; linarith [min_le_left d upper]
  have hHUpper : H < upper := by dsimp [H]; linarith [min_le_right d upper]
  have hConst : ‖f H-Ω₀‖ < tolerance/2 := by
    have hMem := hD (show H ∈ ball 0 d ∩ Ioi 0 from
      ⟨by simpa [Real.dist_eq,abs_of_pos hH] using hHd,hH⟩)
    simpa [dist_eq_norm] using hMem
  refine ⟨H,hH,hHUpper,fun law => ?_⟩
  have hSites : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (n+1),
      ‖smallAlphaGammaProfile hα hs.1 p law j 0 H hH-Ω₀‖ ≤ tolerance := by
    apply eventually_allFiniteChoices
    intro j
    have hj := tendsto_smallAlphaGammaProfile_fixedImaginary hα hs p law j H hH
    filter_upwards [hj.eventually (ball_mem_nhds (f H) (half_pos hTolerance))] with n hn
    have hN : ‖smallAlphaGammaProfile hα hs.1 p law (j n) 0 H hH-f H‖ < tolerance/2 :=
      by simpa [dist_eq_norm] using hn
    have h := norm_add_le (smallAlphaGammaProfile hα hs.1 p law (j n) 0 H hH-f H) (f H-Ω₀)
    rw [sub_add_sub_cancel] at h
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp hSites
  refine eventually_atTop.mpr ⟨N+1,fun n hn j => ?_⟩
  cases n with
  | zero => omega
  | succ n => exact hN n (by omega) j

/-- `localsmallalpha`: the imaginary-axis seed supplies the top
edge for a branch staying in the fixed neighborhood of the zero seed. -/
theorem exists_smallBootstrap_topEdge_of_seed {α s upper width radius : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (p : RemovalCutoff α)
    (hUpper : 0 < upper) (hWidth : 0 < width) (hRadius : 0 < radius)
    (Ω : ℝ → ℝ → AngularProfilePair)
    (hBranch : ∀ E H, 0 < H → H < upper → |E| ≤ width →
      ‖Ω E H-angularConstantProfile (angularZeroSeedValue (α/2):ℂ)‖ ≤ radius/4) :
    let β := α/2
    let q₀ := angularZeroSeedValue β
    ∃ H, ∃ hH : 0 < H, H < upper ∧ ∃ d > 0, d ≤ width ∧
      ∀ ε : ℝ, 0 < ε → Real.Gamma (1-β)*ε ≤ q₀/2 → ε ≤ H^2 →
        ∀ law : EntryLaw α, ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, ∀ E : ℝ, |E| ≤ d →
        SmallBootstrapAdmissible (half_pos hα.1) (by dsimp [β]; linarith [hα.2] : β < 1) hs.1
          (removedLawAtCutoff p law n) j E H hH (Ω E H) ε radius := by
  intro β q₀
  have hq : 0 < q₀ := angularZeroSeedValue_pos (half_pos hα.1) (by dsimp [β]; linarith [hα.2])
  let Ω₀ := angularConstantProfile (q₀:ℂ)
  have hMid : q₀ ≤ smallAngularMidpoint Ω₀ := by
    change q₀ ≤ (↑q₀ : ℂ).re
    simp only [Complex.ofReal_re,le_refl]
  obtain ⟨H,hH,hHU,hCenter⟩ :=
    exists_smallBootstrap_center hα hs p hUpper
      (tolerance := min (radius/4) (q₀/4)) (lt_min (by positivity) (by positivity))
  refine ⟨H,hH,hHU,?_⟩
  exact exists_smallBootstrap_topEdge hα hs p hH hWidth hRadius hq Ω₀ (fun E => Ω E H)
    hMid (fun E hE => hBranch E H hH hHU hE) hCenter

end LevyProbe
