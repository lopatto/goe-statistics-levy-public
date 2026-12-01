module

public import Gaussian.DysonGOEWindowCoupling
public import Gaussian.ShortRangeWindowComparison
public import Gaussian.DysonWindowCenterQuantileTime

/-! Exact fixed-label shortening transfers full rigidity to the adapted shortened path. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal unitInterval

namespace LevyProbe

/-- On the original coupled carrier, a fixed label's ordered shortened
solution differs from the centered full window by at most the horizon
times the interior omitted-force bound, uniformly in all times and ranks. -/
theorem ae_dysonGOEWindowCoupling_fixedLabel_shortened_sub_centered_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → Fin n → ℝ}
    {T : ℝ≥0} {C : Ω → DysonWindowPath n T}
    {S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (hS : DysonGOEWindowCoupling P x C S) {R : Measure (Ω × UpperEntries n)}
    (hR : R ≤ P.prod (goe n)) (a : I)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (ext : Finset (Fin n)) {bound : ℝ}
    {X : Ω × UpperEntries n → DysonWindowPath n T}
    (m : Ω × UpperEntries n → C(Icc (0:ℝ) (T:ℝ),ℝ)) :
    let hT := NNReal.coe_nonneg T
    let d := dysonGOEInterpolatedStart x a.val
    let Z (p : Ω × UpperEntries n) := S (d p,C p.1)
    let F (p : Ω × UpperEntries n) := shortRangeExteriorForcePath J ext (n:ℝ) (Z p) (m p)
    (∀ᵐ p ∂(P.prod (goe n)), AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J (n:ℝ))
      (d p) (C p.1+dysonWindowSignalPrimitive hT (F p)) (X p) ∧ ∀ t, StrictMono (X p t)) →
    (∀ᵐ p ∂R, ‖F p-shortRangeExteriorForcePath J Finset.univ (n:ℝ) (Z p) (m p)‖ ≤ bound) →
    ∀ᵐ p ∂R, ‖X p-dysonWindowCenteredByRate hT (Z p) (m p)‖ ≤ T*bound := by
  intro hT d Z F hX hBound
  filter_upwards [ae_mono hR (hS.solution a.property),ae_mono hR hX,hBound] with p hFull hShort hForce
  exact (norm_shortRangeWindow_sub_centered_le hT J hJ ext hFull (m p) hShort.1 hShort.2).trans
    (mul_le_mul_of_nonneg_left hForce hT)

/-- LSY (3.74). Subtracting the physical center preserves the individual
full rigidity error. The shortening adds a single uniform path error. -/
theorem abs_shortRange_sub_centered_quantile_le
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {X Z : DysonWindowPath n T}
    (m : C(Icc (0:ℝ) T,ℝ)) {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 T))
    (hγ₀ : γ 0 = 0)
    (hRate : ∀ (u : ℝ) (hu : u ∈ Ioo (0:ℝ) T), HasDerivAt γ
      (-m ⟨u,Ioo_subset_Icc_self hu⟩) u)
    {close error : ℝ} (hClose : ‖X-dysonWindowCenteredByRate hT Z m‖ ≤ close)
    (t : Icc (0:ℝ) T) (i : Fin n) (q : ℝ) (hRig : |Z t i-q| ≤ error) :
    |X t i-(q-γ t.val)| ≤ close+error := by
  let Y := dysonWindowCenteredByRate hT Z m
  have hY : Y t i = Z t i-γ t.val := by
    unfold Y
    rw [dysonWindowCenteredByRate_eq_sub_quantile_displacement hT Z m hγ hRate,
      hγ₀,sub_zero]
  have hPoint : |X t i-Y t i| ≤ close := by
    calc
      _ ≤ ‖(X-Y) t‖ := norm_le_pi_norm ((X-Y) t) i
      _ ≤ ‖X-Y‖ := ContinuousMap.norm_coe_le_norm (X-Y) t
      _ ≤ _ := hClose
  rw [show X t i-(q-γ t.val) = (X t i-Y t i)+(Z t i-q) by rw [hY]; ring]
  exact (abs_add_le _ _).trans (add_le_add hPoint hRig)

end LevyProbe
