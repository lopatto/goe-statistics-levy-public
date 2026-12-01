module

public import Gaussian.ShortRangeAnchoredDrift
public import Gaussian.ShortRangeFiniteSpeedPointwise
public import Gaussian.ShortRangeStochasticWeightedTail

/-! The pointwise shortened-flow bounds give the stochastic tail for the selected kernel. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal BigOperators ContDiff ENNReal

namespace LevyProbe

/-- LSY (4.7)–(4.28) on one deterministic window. The selected kernel column is
anchored at the actual source, and the particle drift has the original shortened
interaction and exterior force. The geometry need only hold while the window is safe. -/
theorem measure_shortRangeAnchoredColumn_entryTail_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n left right localRadius rateRadius driftRadius outerLeft outerRight : ℕ}
    (hLocal : localRadius ≤ rateRadius) (hR : rateRadius ≤ driftRadius)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s : ℝ≥0 => B i s w))
    (T : ℝ≥0) (X : Ω → DysonWindowPath n T)
    (hX : ∀ w, X w ∈ shortRangeDistinctParticlePaths n 0 T)
    (hPrefix : ∀ (s : ℝ≥0) (hs : s ≤ T), Measurable[ℱ s] (fun w =>
      restrictDysonWindowPath (NNReal.coe_le_coe.mpr hs) (X w)))
    (F reference : ℝ → Ω → Fin n → ℝ) (θ : ℝ → Ω → ℝ)
    (hFA : ∀ s : ℝ≥0, Measurable[ℱ s] (F s)) (hθA : ∀ s : ℝ≥0, Measurable[ℱ s] (θ s))
    (hFC : ∀ w, Continuous (fun s => F s w)) (hθC : ∀ w, Continuous (fun s => θ s w))
    (source target l r : Fin n) (hl : left ≤ l.val) (hr : r.val ≤ right)
    (hlOuter : outerLeft+rateRadius ≤ l.val) (hrOuter : r.val+rateRadius ≤ outerRight)
    (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {a b u v N ν K S E A H p δ L σ : ℝ}
    (hN : 0 < N) (hν : 0 ≤ ν) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hA : 0 < A) (hH : 0 ≤ H) (hδ : 0 < δ) (hσ : σ^2 = 2/N)
    (hSmall : ν*(S*(rateRadius:ℝ)+2*E)/2 ≤ 1)
    (hPlateL : ∀ x ≤ a, ψ x = u) (hPlateR : ∀ x ≥ b, ψ x = v)
    (hψ₁ : ∀ x, |deriv ψ x| ≤ 1) (hψ₂ : ∀ x, |deriv (deriv ψ) x| ≤ K) :
    let x (s : ℝ) (w : Ω) := extendDysonWindowPath (NNReal.coe_nonneg T) (X w) s
    let d (s : ℝ) (w : Ω) := shortRangeAnchoredDrift (shortRangeIndexNeighbors left right driftRadius) N
      (x s w) (F s w) (θ s w)
    let f := shortRangeAnchoredColumn X left right rateRadius N⁻¹ source
    let Λ := (2*(rateRadius:ℝ))*(Real.exp 1*ν^2/N)+(ν^2/2+ν*K/2)*(2*(localRadius:ℝ)/N)+
      ν*(2*A*(1+Real.log (n:ℝ))+H)+(ν^2+ν*K)/N
    (∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      x s w i = x 0 w i+σ*(B i s.toNNReal w-B i 0 w)+∫ z in (0:ℝ)..s, d z w i) →
    (∀ s ∈ Icc (0:ℝ) T, ∀ w ∈ G s, Monotone (x s w) ∧ x s w l < a ∧ b < x s w r ∧
      (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |x s w i-reference s w i| ≤ E) ∧
      (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
        |reference s w i-reference s w j| ≤ S*(Nat.dist i.val j.val:ℝ)) ∧
      (∀ i : Fin n, l < i → i < r → |F s w i-θ s w| ≤ H) ∧
      ∀ i : Fin n, l < i → i < r →
        ∀ j ∈ shortRangeIndexNeighbors left right driftRadius i \ shortRangeLocalBand localRadius i,
          (Nat.dist i.val j.val:ℝ)/A ≤ N*|x s w i-x s w j|) →
    (∀ᵐ w ∂P, w ∈ G 0 → ψ (x 0 w source) ≤ L) →
    (∀ s ∈ Icc (0:ℝ) T, ∀ w ∈ G s, p ≤ ν*ψ (x s w target)) →
    P {w | (∀ s ∈ Icc (0:ℝ) T, w ∈ G s) ∧ ∃ s ∈ Icc (0:ℝ) T, δ < |f s w target|} ≤
      ENNReal.ofReal (Real.exp (Λ*(T:ℝ))*Real.exp (ν*L)/(Real.exp p*δ^2)) := by
  classical
  intro x d f Λ hSDE hGeom hInit hFar
  let rate (s : ℝ) (w : Ω) := shortRangeIndexRate left right rateRadius N⁻¹ (x s w)
  let g (s : ℝ) (i : Fin n) (w : Ω) := shortRangeGenerator (rate s w) (f s w) i
  let c (i j : Fin n) : ℝ := if j ∈ shortRangeLocalBand localRadius i then 1 else 0
  let residual (s : ℝ) (i : Fin n) (w : Ω) :=
    (∑ j ∈ shortRangeIndexNeighbors left right driftRadius i \ shortRangeLocalBand localRadius i,
      (N*(x s w i-x s w j))⁻¹)+F s w i-θ s w
  have hν' : 0 ≤ N⁻¹ := inv_nonneg.mpr hN.le
  have hCol w := shortRangeAnchoredColumn_equation X left right rateRadius hν' source w (hX w)
  have hColA s := shortRangeAnchoredColumn_adapted X left right rateRadius hν' source hX hPrefix s
  have hxA s := measurable_extendDysonWindowPath_of_adapted_prefix X hPrefix s
  have hdA (s : ℝ≥0) (i : Fin n) : Measurable[ℱ s] (fun w => d s w i) := by
    letI : MeasurableSpace Ω := ℱ s
    exact measurable_shortRangeAnchoredDrift _ N (x s) (F s) (θ s) (hxA s) (hFA s) (hθA s) i
  have hdC (w : Ω) (i : Fin n) : Continuous (fun s => d s w i) :=
    continuous_shortRangeAnchoredDrift _ N (X w) (hX w) (fun s => F s w) (fun s => θ s w)
      (hFC w) (hθC w) i
  obtain ⟨hcSym,hc,hRow,_⟩ := shortRange_localBand_ito_data left right localRadius rateRadius hLocal
    (fun _ : Fin n => (0:ℝ)) hN
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (Nat.zero_lt_of_lt source.isLt)
  have hHH : 0 ≤ 2*A*(1+Real.log (n:ℝ))+H := by
    have := Real.log_nonneg hn
    positivity
  have hψDiff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hInitEnergy : ∀ᵐ w ∂P, w ∈ G 0 →
      ∑ i, Real.exp (ν*ψ (x 0 w i))*(f 0 w i)^2 ≤ Real.exp (ν*L) := by
    filter_upwards [hInit] with w hw hSafe
    have hAt (i : Fin n) : f 0 w i = if i = source then 1 else 0 := (hCol w).2.1 i
    rw [Finset.sum_eq_single source]
    · rw [hAt source,ite_eq_left rfl,one_pow,mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw hSafe) hν)
    · intro i _ hi
      simp only [hAt i,ite_eq_right hi,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    · simp
  exact measure_shortRange_exponential_cutoff_entryTail_le hB hBC T G hG hOpen
    (fun s i w => x s w i) (fun s i w => f s w i) g (fun s i w => d s w i) residual rate c
    (fun i => (measurable_pi_apply i).comp (hxA 0)) (hColA 0).1
    (fun s => (hColA s).2) hdA (fun w => (hCol w).1) hdC
    hψ hPlateL hPlateR hN hσ hν (by positivity) (by positivity) hK hHH (Real.exp_nonneg _) hδ
    hcSym hc hRow hψ₁ hψ₂ (.of_forall fun w => (hCol w).2.2) hSDE
    (fun s hs => .of_forall fun w hGw => by
      obtain ⟨hOrder,hXL,hXR,hRigid,hRef,hF,hLower⟩ := hGeom s hs w hGw
      obtain ⟨hSymRate,hLocalRate,hDrift,hRest,hWeight⟩ :=
        shortRange_finiteSpeed_pointwise_bounds hLocal hR (x s w) (reference s w) (F s w)
          hOrder l r hl hr hlOuter hrOuter hψDiff hψ₁ hN hν hS hA hH hSmall hPlateL hPlateR
          hXL hXR hRigid hRef hF hLower
      exact ⟨hSymRate,hLocalRate,fun _ => rfl,hDrift,hRest,hWeight⟩) hInitEnergy target hFar

end LevyProbe
