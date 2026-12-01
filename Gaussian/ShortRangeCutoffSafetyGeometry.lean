module

public import Gaussian.ShortRangeFiniteSpeedSafety
public import Gaussian.ShortRangeRigidityCutoffGeometry

/-! Rigidity, the two plateaus, and the drift budgets define a closed stopping event. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- The physical bounds defining a safe observation of a restarted cutoff column. -/
def shortRangeCutoffSafe {n : ℕ} (outerLeft outerRight : ℕ) (l r source target : Fin n)
    (ψ : ℝ → ℝ) (a b margin N C S E H ν L p : ℝ)
    (initial x reference F : Fin n → ℝ) (θ : ℝ) : Prop :=
  Monotone x ∧ x l ≤ a-margin ∧ b+margin ≤ x r ∧
    (∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |x i-reference i| ≤ E) ∧
    (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      |reference i-reference j| ≤ S*(Nat.dist i.val j.val:ℝ)) ∧
    (∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      (Nat.dist i.val j.val:ℝ) ≤ N*C*|reference i-reference j|) ∧
    (∀ i : Fin n, l < i → i < r → |F i-θ| ≤ H) ∧ ψ (initial source) ≤ L ∧ p ≤ ν*ψ (x target)

/-- Adapted continuous particle, reference, and exterior force observations give
the specific stopped cutoff event. A positive plateau margin keeps the strict
derivative-support condition inside a closed safety set. -/
theorem shortRange_cutoff_safetyGeometry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    {left right localRadius driftRadius outerLeft outerRight : ℕ}
    (l r source target : Fin n) (hl : left ≤ l.val) (hr : r.val ≤ right)
    (hlOuter : outerLeft+driftRadius ≤ l.val) (hrOuter : r.val+driftRadius ≤ outerRight)
    (x reference F : ℝ → Ω → Fin n → ℝ) (θ : ℝ → Ω → ℝ) (ψ : ℝ → ℝ)
    (hxA : ∀ s : ℝ≥0, Measurable[ℱ s] (x s)) (hRefA : ∀ s : ℝ≥0, Measurable[ℱ s] (reference s))
    (hFA : ∀ s : ℝ≥0, Measurable[ℱ s] (F s)) (hθA : ∀ s : ℝ≥0, Measurable[ℱ s] (θ s))
    (hxC : ∀ w, Continuous (fun s => x s w)) (hReferenceC : ∀ w, Continuous (fun s => reference s w))
    (hFC : ∀ w, Continuous (fun s => F s w)) (hθC : ∀ w, Continuous (fun s => θ s w))
    (hψ : Continuous ψ) {a b margin N C S E H ν L p : ℝ}
    (hMargin : 0 < margin) (hN : 0 < N) (hC : 0 < C) (hError : 4*N*C*E ≤ (localRadius:ℝ)) :
    let G (s : ℝ) := {w : Ω | shortRangeCutoffSafe outerLeft outerRight l r source target
      ψ a b margin N C S E H ν L p (x 0 w) (x s w) (reference s w) (F s w) (θ s w)}
    (∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s)) ∧ (∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s}) ∧
    (∀ s w, w ∈ G s → x s w l < a ∧ b < x s w r ∧
      ∀ i : Fin n, l < i → i < r → ∀ j ∈
        shortRangeIndexNeighbors left right driftRadius i \ shortRangeLocalBand localRadius i,
        (Nat.dist i.val j.val:ℝ)/(2*C) ≤ N*|x s w i-x s w j|) := by
  classical
  intro G
  let band (i : Fin n) := i.val ∈ Icc outerLeft outerRight
  let score (s : ℝ) (k : Fin 7 × Fin n × Fin n) (w : Ω) : ℝ :=
    let i := k.2.1
    let j := k.2.2
    match k.1.val with
    | 0 => if i ≤ j then x s w i-x s w j else 0
    | 1 => if band i then |x s w i-reference s w i|-E else 0
    | 2 => if band i ∧ band j then |reference s w i-reference s w j|-S*(Nat.dist i.val j.val:ℝ) else 0
    | 3 => if band i ∧ band j then (Nat.dist i.val j.val:ℝ)-N*C*|reference s w i-reference s w j| else 0
    | 4 => if l < i ∧ i < r then |F s w i-θ s w|-H else 0
    | 5 => max (x s w l-(a-margin)) (b+margin-x s w r)
    | _ => max (ψ (x 0 w source)-L) (p-ν*ψ (x s w target))
  have hInitA (s : ℝ≥0) : Measurable[ℱ s] (x 0) := by
    apply (hxA 0).mono (ℱ.mono (zero_le (a:=s))) le_rfl
  have hScoreA (s : ℝ≥0) (k : Fin 7 × Fin n × Fin n) : Measurable[ℱ s] (score s k) := by
    letI : MeasurableSpace Ω := ℱ s
    obtain ⟨k,i,j⟩ := k
    have mx a := (measurable_pi_apply a).comp (hxA s)
    have mr a := (measurable_pi_apply a).comp (hRefA s)
    have mf a := (measurable_pi_apply a).comp (hFA s)
    have mInit := (measurable_pi_apply source).comp (hInitA s)
    fin_cases k <;> simp only [score]
    · split_ifs
      · exact (mx i).sub (mx j)
      · exact measurable_const
    · split_ifs
      · exact ((mx i).sub (mr i)).abs.sub_const E
      · exact measurable_const
    · split_ifs
      · exact ((mr i).sub (mr j)).abs.sub_const _
      · exact measurable_const
    · split_ifs
      · exact (((mr i).sub (mr j)).abs.const_mul (N*C)).const_sub _
      · exact measurable_const
    · split_ifs
      · exact ((mf i).sub (hθA s)).abs.sub_const H
      · exact measurable_const
    · exact ((mx l).sub_const (a-margin)).max ((mx r).const_sub (b+margin))
    · exact ((hψ.measurable.comp mInit).sub_const L).max
        (((hψ.measurable.comp (mx target)).const_mul ν).const_sub p)
  have hScoreC (w : Ω) (k : Fin 7 × Fin n × Fin n) : Continuous (fun s => score s k w) := by
    obtain ⟨k,i,j⟩ := k
    have cx i := (continuous_apply i).comp (hxC w)
    have cr i := (continuous_apply i).comp (hReferenceC w)
    have cf i := (continuous_apply i).comp (hFC w)
    fin_cases k <;> simp only [score]
    · split_ifs
      · exact (cx i).sub (cx j)
      · exact continuous_const
    · split_ifs
      · exact ((cx i).sub (cr i)).abs.sub continuous_const
      · exact continuous_const
    · split_ifs
      · exact ((cr i).sub (cr j)).abs.sub continuous_const
      · exact continuous_const
    · split_ifs
      · exact continuous_const.sub (((cr i).sub (cr j)).abs.const_mul (N*C))
      · exact continuous_const
    · split_ifs
      · exact ((cf i).sub (hθC w)).abs.sub continuous_const
      · exact continuous_const
    · exact ((cx l).sub continuous_const).max (continuous_const.sub (cx r))
    · exact continuous_const.max (continuous_const.sub ((hψ.comp (cx target)).const_mul ν))
  have hEG (s : ℝ) : G s = {w | ∀ k, score s k w ≤ 0} := by
    ext w
    constructor
    · rintro ⟨hOrder,hL,hR,hRigid,hUpper,hLower,hForce,hInit,hFar⟩ ⟨k,i,j⟩
      fin_cases k <;> simp only [score]
      · split_ifs with h
        · exact sub_nonpos.mpr (hOrder h)
        · exact le_rfl
      · split_ifs with h
        · exact sub_nonpos.mpr (hRigid i h)
        · exact le_rfl
      · split_ifs with h
        · exact sub_nonpos.mpr (hUpper i j h.1 h.2)
        · exact le_rfl
      · split_ifs with h
        · exact sub_nonpos.mpr (hLower i j h.1 h.2)
        · exact le_rfl
      · split_ifs with h
        · exact sub_nonpos.mpr (hForce i h.1 h.2)
        · exact le_rfl
      · exact max_le (sub_nonpos.mpr hL) (sub_nonpos.mpr hR)
      · exact max_le (sub_nonpos.mpr hInit) (sub_nonpos.mpr hFar)
    · intro hw
      change (∀ k, score s k w ≤ 0) at hw
      have hP := hw (5,source,source)
      have hWeight := hw (6,source,source)
      simp only [score] at hP hWeight
      obtain ⟨hL,hR⟩ := max_le_iff.mp hP
      obtain ⟨hInit,hFar⟩ := max_le_iff.mp hWeight
      refine ⟨?_,sub_nonpos.mp hL,sub_nonpos.mp hR,?_,?_,?_,?_,sub_nonpos.mp hInit,sub_nonpos.mp hFar⟩
      · intro i j hij
        exact sub_nonpos.mp (by simpa only [score,Fin.val_zero,ite_eq_left hij] using hw (0,i,j))
      · intro i hi
        have h := hw (⟨1,by decide⟩,i,i)
        change (if band i then |x s w i-reference s w i|-E else 0) ≤ 0 at h
        rw [ite_eq_left (show band i from hi)] at h
        exact sub_nonpos.mp h
      · intro i j hi hj
        have h := hw (⟨2,by decide⟩,i,j)
        change (if band i ∧ band j then |reference s w i-reference s w j|-S*(Nat.dist i.val j.val:ℝ) else 0) ≤ 0 at h
        rw [ite_eq_left (show band i ∧ band j from ⟨hi,hj⟩)] at h
        exact sub_nonpos.mp h
      · intro i j hi hj
        have h := hw (⟨3,by decide⟩,i,j)
        change (if band i ∧ band j then (Nat.dist i.val j.val:ℝ)-N*C*|reference s w i-reference s w j| else 0) ≤ 0 at h
        rw [ite_eq_left (show band i ∧ band j from ⟨hi,hj⟩)] at h
        exact sub_nonpos.mp h
      · intro i hi hj
        have h := hw (⟨4,by decide⟩,i,i)
        change (if l < i ∧ i < r then |F s w i-θ s w|-H else 0) ≤ 0 at h
        rw [ite_eq_left (show l < i ∧ i < r from ⟨hi,hj⟩)] at h
        exact sub_nonpos.mp h
  obtain ⟨hm,ho⟩ := shortRange_finiteSpeed_safety_observed (P:=P) (ℱ:=ℱ)
    score hScoreA (Eventually.of_forall hScoreC)
  refine ⟨?_,?_,?_⟩
  · intro s
    rw [hEG]
    exact hm s
  · filter_upwards [ho] with w hw
    simpa only [hEG,mem_ofPred_eq] using hw
  · rintro s w ⟨_,hL,hR,hRigid,_,hLower,_,_,_⟩
    refine ⟨by linarith only [hL,hMargin],by linarith only [hR,hMargin],?_⟩
    intro i hi hj
    exact shortRange_far_drift_gap_of_classical_rigidity l r hl hr hlOuter hrOuter
      (x s w) (reference s w) hN hC hError hRigid hLower hi.le hj.le

end LevyProbe
