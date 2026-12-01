module

public import Gaussian.DysonClusterCappedConfigurationDrift
public import Gaussian.DysonClusterFilteredCrossing
public import Gaussian.ShortRangeCappedPositionBound

/-! The logarithmic barrier on actual adapted capped particle equations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval NNReal ENNReal

namespace LevyProbe

/-- A fixed closed exterior separation gives a radius crossing estimate that is uniform
in the inner gap cap of the adapted forced solution. -/
theorem measure_shortRange_cappedCluster_crossing_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {n : ℕ} (T : ℝ≥0) (J : Fin (n+1) → Finset (Fin (n+1)))
    (hSym : ∀ i j, j ∈ J i ↔ i ∈ J j) (hNo : ∀ i, i ∉ J i)
    (A : Finset (Fin (n+1))) {i j : A} (hPair : j.val ∈ J i.val)
    {N γ ξ M K c ℓ d U : ℝ} (hN : 0 < N) (hγ : 0 < γ) (hξ : 0 < ξ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hc : 0 ≤ c) (hℓ : 0 < ℓ) (hℓd : ℓ < d) (hdU : d ≤ U)
    (z : Ω → Fin (n+1) → ℝ) (W F X : Ω → DysonWindowPath (n+1) T)
    (Δ : ℝ≥0 → ℝ≥0 → Ω → A → ℝ)
    (hX : ∀ w, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N γ) (z w)
      (dysonWindowForcedSignal (NNReal.coe_nonneg T) (W w) (F w)) (X w))
    (hz : Measurable[ℱ 0] z)
    (hXA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (X w)))
    (hFA : ∀ (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun w =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (F w)))
    (hW : ∀ (u w : ℝ≥0), u ≤ w → w ≤ T → ∀ i : A, ∀ᵐ p ∂P,
      extendDysonWindowPath (NNReal.coe_nonneg T) (W p) w i.val-
        extendDysonWindowPath (NNReal.coe_nonneg T) (W p) u i.val = Δ u w p i)
    (hInc : ∀ (u w : ℝ≥0) (h : u ≤ w), w ≤ T →
      HasLaw (Δ u w) (Measure.pi fun _ : A => gaussianReal 0
        ⟨(2/N)*((w:ℝ)-(u:ℝ)),mul_nonneg (by positivity) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))⟩) P ∧
      Indep (MeasurableSpace.comap (Δ u w) inferInstance) (ℱ u) P)
    (hForce : ∀ w (s : Icc (0:ℝ) (T:ℝ)) i, |F w s i| ≤ M) :
    let hT := NNReal.coe_nonneg T
    let M' := N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*ξ⁻¹)+M
    let Q := 2*(Real.sqrt (Fintype.card A:ℝ)*M')
    let R (s : ℝ) (w : Ω) := dysonClusterRadiusSq (fun i : A => (extendDysonWindowPath hT (X w) s) i.val)
    let A₀ := {w | d ≤ dysonClusterRadiusSq (fun i : A => z w i.val)}
    let G := dysonClusterCappedGuard hT A γ ξ K U X
    (4*Q ≤ c*(2/N)) → (∀ δ ≤ U, Q*Real.sqrt δ ≤ (2/N)/2) →
    P {w | w ∈ A₀ ∧ ∃ u ∈ Icc (0:ℝ) T, R u w < ℓ ∧ ∀ s ∈ Icc (0:ℝ) u, w ∈ G s} ≤
      ENNReal.ofReal (max 0 (dysonClusterLogSqrt c (2*U)-dysonClusterLogSqrt c d)/
        (dysonClusterLogSqrt c (2*U)-dysonClusterLogSqrt c ℓ)) := by
  classical
  intro hT M' Q R A₀ G hComp hSmall
  let _ : Nonempty A := ⟨i⟩
  let S (u : Fin (n+1) → ℝ) (a : A) := u a.val
  let x₀ (s : ℝ) (w : Ω) := extendDysonWindowPath hT (X w) s
  let f₀ (s : ℝ) (w : Ω) := extendDysonWindowPath hT (F w) s
  let cap := shortRangeCappedRepulsion J N γ
  let x (s : ℝ) (w : Ω) := S (x₀ s w)
  let r (s : ℝ) (w : Ω) := S (cap (x₀ s w)+f₀ s w)
  let C (a b : Fin (n+1)) : ℝ := if b ∈ J a then 1 else 0
  let H (s : ℝ) (w : Ω) (a : A) :=
    N⁻¹*(∑ b ∈ Finset.univ \ A, C a.val b/(x₀ s w a.val-x₀ s w b))+f₀ s w a.val
  let D := N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*γ⁻¹)+M
  have hSU : Continuous S := continuous_pi fun a : A => continuous_apply (a.val:Fin (n+1))
  have hCap := (lipschitzWith_shortRangeCappedRepulsion J hN hγ).continuous
  have hXMeas : Measurable X := by
    have h := (hXA T le_rfl).mono (ℱ.le _) le_rfl
    have he : (fun w => restrictDysonWindowPath (le_refl (T:ℝ)) (X w)) = X := by
      funext w
      apply ContinuousMap.ext
      intro t
      rfl
    rwa [he] at h
  have hxM (s : ℝ) : Measurable (x s) := hSU.measurable.comp
    ((ContinuousMap.measurable_eval (projIcc 0 (T:ℝ) hT s)).comp hXMeas)
  have hxA (s : ℝ≥0) : Measurable[ℱ s] (x s) := hSU.measurable.comp
    (measurable_extendDysonWindowPath_of_adapted_prefix X hXA s)
  have hrA (s : ℝ≥0) : Measurable[ℱ s] (r s) := hSU.measurable.comp
    ((hCap.measurable.comp (measurable_extendDysonWindowPath_of_adapted_prefix X hXA s)).add
      (measurable_extendDysonWindowPath_of_adapted_prefix F hFA s))
  have hxC (w : Ω) : Continuous (fun s => x s w) := hSU.comp (continuous_extendDysonWindowPath hT (X w))
  have hrC (w : Ω) (a : A) : Continuous (fun s => r s w a) := (continuous_apply a).comp
    (hSU.comp ((hCap.comp (continuous_extendDysonWindowPath hT (X w))).add
      (continuous_extendDysonWindowPath hT (F w))))
  have hF (s : ℝ) (w : Ω) (a : Fin (n+1)) : |f₀ s w a| ≤ M := hForce w (projIcc 0 (T:ℝ) hT s) a
  have hD : 0 ≤ D := by unfold D; positivity
  have hM' : 0 ≤ M' := by unfold M'; positivity
  have hrB (w : Ω) (a : A) (s : ℝ) : |r s w a| ≤ D := by
    have h := (norm_le_pi_norm (cap (x₀ s w)) a.val).trans
      (norm_shortRangeCappedRepulsion_le J hN hγ (x₀ s w))
    exact (abs_add_le ..).trans (add_le_add (by simpa only [Real.norm_eq_abs] using h) (hF s w a.val))
  have hAM : MeasurableSet[ℱ 0] A₀ := by
    let _ : MeasurableSpace Ω := ℱ 0
    exact measurableSet_le measurable_const (continuous_dysonClusterRadiusSq.measurable.comp (hSU.measurable.comp hz))
  have hGM (s : ℝ) : MeasurableSet (G s) := measurableSet_dysonClusterCappedGuard hT A γ ξ K U hXMeas s
  have hGA (s : ℝ≥0) (_ : (0:ℝ≥0) ≤ s) : MeasurableSet[ℱ s] (G s) :=
    measurableSet_dysonClusterCappedGuard_of_adapted A γ ξ K U X hXA s
  have hGO (w : Ω) : IsOpen {s : ℝ | w ∉ G s} := isOpen_not_dysonClusterCappedGuard hT A γ ξ K U X w
  have hCS (a b : A) : C b.val a.val = C a.val b.val := by simp only [C,hSym a.val b.val]
  have hCP (a b : A) : 0 ≤ C a.val b.val := by unfold C; split <;> norm_num
  have hP : 1 ≤ C i.val j.val := by simp [C,hPair]
  have hij : i ≠ j := by rintro rfl; exact hNo i.val hPair
  have hPath (a b : ℝ≥0) (hab : a ≤ b) (_ : (0:ℝ≥0) ≤ a) (hb : b ≤ T) : ∀ᵐ w ∂P,
      x b w = x a w+Δ a b w+fun i => ∫ s in (a:ℝ)..b, r s w i := by
    have hAll : ∀ᵐ w ∂P, ∀ i : A, _ := ae_all_iff.mpr (hW a b hab hb)
    filter_upwards [hAll] with w hw
    funext i
    have h := (hX w).sub_eq_forced_integral hCap
      (show (a:ℝ) ∈ Icc 0 (T:ℝ) from ⟨NNReal.coe_nonneg a,NNReal.coe_le_coe.mpr (hab.trans hb)⟩)
      (show (b:ℝ) ∈ Icc 0 (T:ℝ) from ⟨NNReal.coe_nonneg b,NNReal.coe_le_coe.mpr hb⟩) i.val
    rw [hw i] at h
    change x b w i-x a w i = Δ a b w i+(∫ s in (a:ℝ)..b, r s w i) at h
    change x b w i = x a w i+Δ a b w i+(∫ s in (a:ℝ)..b, r s w i)
    linarith only [h]
  have hData (s : ℝ) (w : Ω) (hG : w ∈ G s) :
      ‖x s w‖ ≤ K ∧ R s w ≤ U ∧
        (∀ a b : A, C a.val b.val ≠ 0 → x s w a ≠ x s w b) ∧
        (∀ a, |H s w a| ≤ M') ∧
        (∀ a, r s w a = N⁻¹*(∑ b : A, C a.val b.val/(x s w a-x s w b))+H s w a) :=
    shortRangeCappedCluster_forceData A J hNo hN hγ hξ hK _ _ hG.2 (hF s w)
  have hR (w : Ω) (hw : w ∈ A₀) : d ≤ R 0 w := by
    change d ≤ dysonClusterRadiusSq (fun a : A => extendDysonWindowPath hT (X w) 0 a.val)
    rw [extendDysonWindowPath_of_mem hT _ (left_mem_Icc.2 hT),(hX w).initial]
    exact hw
  apply measure_dysonCluster_filteredRadiusPrefixCrossing_le (zero_le : (0:ℝ≥0) ≤ T) A₀ hAM G hGM hGA
    (ae_of_all P hGO) x r H Δ hxM hxA hxC hrC hrA (fun a b => C a.val b.val) hCP hCS hij hP hN hM' hc
    hK hD hℓ hℓd hdU (fun a b h _ hb => hInc a b h hb) hPath
    (ae_of_all P fun w i s _ => hrB w i s) (fun s _ => ae_of_all P fun w hw => (hData s w hw).1)
    hComp hSmall (ae_of_all P hR)
  exact fun s _ => ae_of_all P fun w _ hG _ => (hData s w hG).2

end LevyProbe
