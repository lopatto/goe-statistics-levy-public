module

public import Gaussian.ShortRangeActualCutoffWindow
public import Gaussian.ShortRangeFiniteSpeedUnionBudget

/-! The original two-time conclusion from the native shortened equation and its common good event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal ContDiff

namespace LevyProbe

/-- The actual shortened solution under the source rigidity and force event satisfies
LSY v4 Theorem 4.1 simultaneously for all late and early dates separated by at most
the short cutoff divided by the particle number. The same event covers all three
rank alternatives of LSY v4. -/
theorem exists_shortRange_actual_finiteSpeed_event
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m)
    {n left right r R driftRadius outerLeft outerRight guard rankDistance : ℕ}
    (hn : 2 ≤ n) (hrR : r ≤ R) (hRDrift : R ≤ driftRadius) (hR : 0 < R)
    {T : ℝ≥0} (hT : (T:ℝ) ≤ R)
    (X Wnoise F : Ω → DysonWindowPath n T) (hX : Measurable X)
    (z : Ω → Fin n → ℝ) (B : Fin n → ℝ≥0 → Ω → ℝ) {W C E H J c halfWidth σ : ℝ}
    (hWnoise : ∀ᵐ w ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), ∀ i, Wnoise w t i = σ*B i t.val.toNNReal w)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => B i t w))
    (hActual : ∀ᵐ w ∂P, AdditiveDriftWindowSolves (NNReal.coe_nonneg T)
      (shortRangeMaskedDysonRepulsion (shortRangeIndexNeighbors left right driftRadius) n)
      (z w) (Wnoise w+dysonWindowSignalPrimitive (NNReal.coe_nonneg T) (F w)) (X w) ∧
      ∀ t, Function.Injective (X w t))
    (good : Set Ω) {D₁ D₂ : ℝ} (hD₂ : 0 < D₂)
    (hGood : P goodᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-(D₁+1))))
    (hW : 1 ≤ W) (hC : 0 < C) (hH : 0 ≤ H) (hc : 0 < c) (hσ : σ^2 = 2/(n:ℝ))
    {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hCutoff : ∀ {a d : ℝ}, 0 ≤ a → 0 < d → ∀ reverse : Bool,
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
        (∀ x ≤ -(a+d), ψ x = if reverse then -(a+d/2) else a+d/2) ∧
        (∀ x ≥ a+d, ψ x = if reverse then a+d/2 else -(a+d/2)) ∧
        (∀ x, |deriv ψ x| ≤ 1) ∧ (∀ x, |deriv (deriv ψ) x| ≤ Cψ/d) ∧
        (∀ x, |ψ x| ≤ |x|) ∧
        (∀ x, (if reverse then x ≤ 0 else 0 ≤ x) → ψ x ≤ 0) ∧
        ∀ {d x : ℝ}, 0 ≤ d → (if reverse then d ≤ x else x ≤ -d) → min d a ≤ ψ x)
    (hExp : ENNReal.ofReal (Real.exp (4*Real.exp 1+4+4*Cψ+2*J+1) /
      (Real.exp (c*W)*((n:ℝ)^(-(D₂+2)))^2)) ≤ ENNReal.ofReal ((n:ℝ)^(-(D₁+5))))
    (hWidth : c*(R:ℝ)*W^2/(n:ℝ) ≤ halfWidth)
    (hGuard : (n:ℝ)*C*(halfWidth+(R:ℝ)/n+1/n+E) ≤ (guard:ℝ))
    (hDistance : (n:ℝ)*C*(c*(R:ℝ)*W^2/n+E) ≤ (rankDistance:ℝ))
    (hError : 4*(n:ℝ)*C*E ≤ (r:ℝ)) (hErrorSmall : E ≤ (R:ℝ)/n)
    (hWeightStep : C+2 ≤ 2*W) (hInitial : E ≤ (R:ℝ)*W/n)
    (hFar : (4*C*(1+Real.log (n:ℝ))+H)/W ≤ J)
    (centerRank core bridge middle outer speed : ℕ)
    (hCore : core+speed ≤ bridge) (hBridge : bridge+speed ≤ middle)
    (hOuter : middle+speed ≤ outer) (hSpeed : speed ≤ core)
    (hLeft : max left (outerLeft+driftRadius)+guard+outer ≤ centerRank)
    (hRight : centerRank+outer+guard ≤ min right (outerRight-driftRadius))
    (hSize : min right (outerRight-driftRadius) < n)
    (hRankDist : rankDistance ≤ guard) (hRankSpeed : rankDistance ≤ speed)
    (hBuffer : middle+2*rankDistance ≤ outer) :
    let ℱ : Filtration ℝ≥0 mΩ := dysonAugmentedFiltration P m hm
    (∀ i, IsFilteredPreBrownianReal ℱ (B i) P) →
    (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X w))) →
    (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (F w))) →
    (∀ a : Fin n, a.val ∈ Icc outerLeft outerRight →
      ∃ (center : Ω → C(Icc (0:ℝ) (T:ℝ),ℝ)) (θ : ℝ → Ω → ℝ)
        (reference : Ω → DysonWindowPath n T),
        Measurable center ∧ (∀ w, Continuous (fun t => θ t w)) ∧
        (∀ᵐ w ∂P, ∀ b d : Icc (0:ℝ) (T:ℝ), center w d-center w b = ∫ t in b.val..d.val, θ t w) ∧
        (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
          restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (dysonWindowCommonRate n (center w)))) ∧
        (∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
          restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (reference w))) ∧
        (∀ s : ℝ≥0, Measurable[ℱ s] (θ s)) ∧
        (∀ᵐ w ∂P, w ∈ good → ∀ t : Icc (0:ℝ) (T:ℝ),
          Monotone (X w t) ∧ Monotone (reference w t) ∧ reference w t a = 0 ∧
          (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |X w t i-center w t-reference w t i| ≤ E) ∧
          (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
            |reference w t i-reference w t j| ≤ (C/(n:ℝ))*(Nat.dist i.val j.val:ℝ)) ∧
          (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
            (Nat.dist i.val j.val:ℝ) ≤ (n:ℝ)*C*|reference w t i-reference w t j|) ∧
          ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |F w t i-θ t.val w| ≤ H)) →
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n:ℝ)^(-D₁)) ∧
      ∀ w ∈ G, ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ t ∈ Icc s (T:ℝ), t-s ≤ (R:ℝ)/n →
        ∀ i j : Fin n,
          ((Nat.dist j.val centerRank ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
            (Nat.dist i.val centerRank ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
            (core < Nat.dist j.val centerRank ∧ core < Nat.dist i.val centerRank ∧
              ((j.val ≤ centerRank ∧ centerRank ≤ i.val) ∨
                (i.val ≤ centerRank ∧ centerRank ≤ j.val)))) →
          shortRangeMeasurableParticleKernel left right R (n:ℝ)⁻¹ i j (X w,(s,t)) ≤ (n:ℝ)^(-D₂) := by
  intro ℱ hB hXP hFP hInputs
  have hnₙ : 0 < n := by omega
  have hnₚ : (0:ℝ) < n := by exact_mod_cast hnₙ
  have hRₚ : (0:ℝ) < R := by exact_mod_cast hR
  have hMesh : (T:ℝ)/(n:ℝ) ≤ (R:ℝ)/n := div_le_div_of_nonneg_right hT hnₚ.le
  obtain ⟨hp,hpFinal⟩ := shortRange_finiteSpeed_section_threshold hn hD₂
  obtain ⟨G,hGM,hGP,hGS⟩ := exists_shortRange_selectedKernel_finiteSpeed_event P hnₙ
    (NNReal.coe_nonneg T) hMesh left right R (inv_nonneg.mpr hnₚ.le) X hX good hGood
    centerRank core bridge middle outer speed hCore hBridge hOuter hp (ε:=ENNReal.ofReal ((n:ℝ)^(-(D₁+5))))
    (by
      intro q hq i j hi
      obtain ⟨I⟩ := exists_shortRange_orientedCutoffWitnesses j i hLeft hRight hSize hRankDist hRankSpeed hBuffer hi
      have hAnchor : I.anchor.val ∈ Icc outerLeft outerRight := by
        have hlo := I.leftMargin
        have hhi := I.rightMargin
        have hla : I.leftGuard.val ≤ I.anchor.val := I.guardLeft
        have hra : I.anchor.val ≤ I.rightGuard.val := I.guardRight
        exact ⟨by omega,by omega⟩
      obtain ⟨center,θ,ref,hCM,hθC,hFTC,hCP,hRP,hθP,hGeom⟩ := hInputs I.anchor hAnchor
      let qStart : ℝ≥0 := ⟨q,hq.1⟩
      let u : ℝ := min (2*((R:ℝ)/n)) ((T:ℝ)-q)
      have hu₀ : 0 ≤ u := le_min (by positivity) (sub_nonneg.mpr hq.2)
      let U : ℝ≥0 := ⟨u,hu₀⟩
      have hqU : qStart+U ≤ T := by
        change q+u ≤ (T:ℝ)
        calc
          q+u ≤ q+((T:ℝ)-q) := add_le_add_right (min_le_right _ _) q
          _ = (T:ℝ) := by ring
      have hClock : (qStart:ℝ)+(U:ℝ) = min (q+2*((R:ℝ)/n)) (T:ℝ) := by
        change q+min (2*((R:ℝ)/n)) ((T:ℝ)-q) = _
        rw [add_min]
        congr 1
        ring
      have hTime : (U:ℝ) ≤ 2*(R:ℝ)/n := by
        change u ≤ _
        rw [mul_div_assoc]
        exact min_le_left _ _
      have hForce : ∀ k : Fin n, I.leftGuard < k → k < I.rightGuard →
          k.val ∈ Icc outerLeft outerRight := by
        intro k hk hk'
        have hlo := I.leftMargin
        have hhi := I.rightMargin
        change I.leftGuard.val < k.val at hk
        change k.val < I.rightGuard.val at hk'
        exact ⟨by omega,by omega⟩
      have hWindow := measure_shortRange_actualCutoffWindow_le P m hm hrR hRDrift hR hqU
        X Wnoise F ref hX z center hCM θ hθC hFTC B hWnoise hBC hActual I good hnₚ hW hC hH hc
        (Real.rpow_pos_of_pos hnₚ (-(D₂+2))) hσ hCψ hCutoff hWidth hGuard hDistance hError hErrorSmall
        hWeightStep hInitial hTime hFar hB hXP hCP hFP hRP hθP
        (hGeom.mono fun _ hw hg t => by
          obtain ⟨hMono,hRef,hZero,hRig,hUpper,hLower,hF⟩ := hw hg t
          exact ⟨hMono,hRef,hZero,hRig,hUpper,hLower,fun k hk hk' => hF k (hForce k hk hk')⟩)
      rw [hClock] at hWindow
      exact hWindow.trans hExp)
  refine ⟨G,hGM,hGP.trans (shortRange_finiteSpeed_union_powerBudget hn D₁),?_⟩
  intro w hw s hs t ht hst i j hij
  exact (hGS w hw s hs t ht hst i j
    (shortRange_finiteSpeed_target_of_threeCriteria j i hSpeed (by omega) hij)).trans hpFinal

end LevyProbe
