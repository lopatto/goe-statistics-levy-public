module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! The full native area partitions into the closed strips used in the error bounds. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set

namespace LevyProbe

private theorem volume_horizontalLine (y : ℝ) : volume {p : ℝ × ℝ | p.2 = y} = 0 := by
  have h : {p : ℝ × ℝ | p.2 = y} = (univ : Set ℝ) ×ˢ {y} := by ext p; simp
  rw [h,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
  simp

private theorem volume_verticalLine (x : ℝ) : volume {p : ℝ × ℝ | p.1 = x} = 0 := by
  have h : {p : ℝ × ℝ | p.1 = x} = {x} ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [h,Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod]
  simp

theorem ae_abs_height_ne (y : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, |p.2| ≠ y := by
  have hSub : {p : ℝ × ℝ | |p.2| = y} ⊆ {p | p.2 = y} ∪ {p | p.2 = -y} := by
    intro p hp
    change |p.2| = y at hp
    by_cases hsgn : 0 ≤ p.2
    · apply Or.inl
      change p.2 = y
      simpa only [abs_of_nonneg hsgn] using hp
    · have h := (abs_of_neg (lt_of_not_ge hsgn)).symm.trans hp
      apply Or.inr
      change p.2 = -y
      linarith only [h]
  have hNull := measure_mono_null hSub (measure_union_null (volume_horizontalLine y) (volume_horizontalLine (-y)))
  rw [ae_iff]
  simpa only [not_not] using hNull

theorem shiftHelffer_exterior_symmetric_strip_eq (r ell : ℝ) :
    (Iic (-r) ∪ Ici r) ×ˢ {y : ℝ | ell ≤ |y|} =
      {p : ℝ × ℝ | r ≤ |p.1| ∧ ell ≤ |p.2|} := by
  ext p
  change ((p.1 ≤ -r ∨ r ≤ p.1) ∧ ell ≤ |p.2|) ↔ (r ≤ |p.1| ∧ ell ≤ |p.2|)
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨?_,hy⟩
    exact hx.elim (fun h => (show r ≤ -p.1 by linarith only [h]).trans (neg_le_abs _))
      (fun h => h.trans (le_abs_self _))
  · rintro ⟨hx,hy⟩
    refine ⟨?_,hy⟩
    by_cases hs : 0 ≤ p.1
    · exact Or.inr (by simpa only [abs_of_nonneg hs] using hx)
    · left
      rw [abs_of_neg (lt_of_not_ge hs)] at hx
      linarith only [hx]

/-- The full integrable area splits at the lower and upper heights and
at the two horizontal endpoints. Every stated strip is closed, and
all shared boundary lines have zero area. -/
theorem integral_shiftHelffer_full_area_eq_closed_strips
    {a b ell h : ℝ} (hEllh : ell ≤ h) {F : ℝ × ℝ → ℂ} (hF : Integrable F) :
    let low := {p : ℝ × ℝ | |p.2| ≤ ell}
    let central := Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}
    let high := Icc a b ×ˢ {y : ℝ | h ≤ |y|}
    let exterior := (Iic a ∪ Ici b) ×ˢ {y : ℝ | ell ≤ |y|}
    (∫ p,F p) = (∫ p in low,F p)+(∫ p in central,F p)+(∫ p in high,F p)+(∫ p in exterior,F p) := by
  intro low central high exterior
  let X := Icc a b
  let Y := {y : ℝ | ell ≤ |y|}
  let L := {p : ℝ × ℝ | |p.2| < ell}
  let H := X ×ˢ {y : ℝ | h < |y|}
  let E := Xᶜ ×ˢ Y
  let Q := X ×ˢ Y
  let T := (univ : Set ℝ) ×ˢ Y
  have hLm : MeasurableSet L := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  have hYm : MeasurableSet Y := (isClosed_le continuous_const continuous_abs).measurableSet
  have hHm : MeasurableSet H := measurableSet_Icc.prod (isOpen_lt continuous_const continuous_abs).measurableSet
  have hEm : MeasurableSet E := measurableSet_Icc.compl.prod hYm
  have hT : Lᶜ = T := by
    ext p
    simp only [L,T,Y,mem_compl_iff,mem_ofPred_eq,mem_prod,mem_univ,true_and,not_lt]
  have hTeq : Q ∪ E = T := by
    ext p
    change ((p.1 ∈ X ∧ ell ≤ |p.2|) ∨ (p.1 ∉ X ∧ ell ≤ |p.2|)) ↔ (True ∧ ell ≤ |p.2|)
    by_cases hp : p.1 ∈ X <;> simp [hp]
  have hQeq : central ∪ H = Q := by
    ext p
    change ((p.1 ∈ X ∧ ell ≤ |p.2| ∧ |p.2| ≤ h) ∨ (p.1 ∈ X ∧ h < |p.2|)) ↔
      (p.1 ∈ X ∧ ell ≤ |p.2|)
    constructor
    · rintro (⟨hx,hy,_⟩|⟨hx,hy⟩)
      · exact ⟨hx,hy⟩
      · exact ⟨hx,hEllh.trans hy.le⟩
    · rintro ⟨hx,hy⟩
      by_cases hY : |p.2| ≤ h
      · exact Or.inl ⟨hx,hy,hY⟩
      · exact Or.inr ⟨hx,lt_of_not_ge hY⟩
  have hDisjE : Disjoint Q E := Set.disjoint_left.mpr fun p hp hq => hq.1 hp.1
  have hDisjH : Disjoint central H := Set.disjoint_left.mpr fun p hp hq =>
    (not_lt_of_ge (show |p.2| ≤ h from hp.2.2)) hq.2
  have hL : (∫ p in L,F p) = ∫ p in low,F p := by
    apply setIntegral_congr_set
    filter_upwards [ae_abs_height_ne ell] with p hp
    change (|p.2| < ell) ↔ (|p.2| ≤ ell)
    exact ⟨le_of_lt,fun hle => lt_of_le_of_ne hle hp⟩
  have hH : (∫ p in H,F p) = ∫ p in high,F p := by
    apply setIntegral_congr_set
    filter_upwards [ae_abs_height_ne h] with p hp
    change (p.1 ∈ X ∧ h < |p.2|) ↔ (p.1 ∈ X ∧ h ≤ |p.2|)
    exact ⟨fun h' => ⟨h'.1,h'.2.le⟩,fun h' => ⟨h'.1,lt_of_le_of_ne h'.2 (Ne.symm hp)⟩⟩
  have hAvoid (x : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ x := by
    rw [ae_iff]
    simpa only [not_not] using volume_verticalLine x
  have hE : (∫ p in E,F p) = ∫ p in exterior,F p := by
    apply setIntegral_congr_set
    filter_upwards [hAvoid a,hAvoid b] with p hp hq
    change (p.1 ∉ Icc a b ∧ ell ≤ |p.2|) ↔ ((p.1 ≤ a ∨ b ≤ p.1) ∧ ell ≤ |p.2|)
    constructor
    · rintro ⟨hOut,hy⟩
      refine ⟨?_,hy⟩
      change ¬ (a ≤ p.1 ∧ p.1 ≤ b) at hOut
      exact (not_and_or.mp hOut).imp (fun h' => (lt_of_not_ge h').le) (fun h' => (lt_of_not_ge h').le)
    · rintro ⟨hOut,hy⟩
      refine ⟨?_,hy⟩
      intro hIn
      exact hOut.elim (fun h' => hp (le_antisymm h' hIn.1)) (fun h' => hq (le_antisymm hIn.2 h'))
  calc
    _ = (∫ p in L,F p)+(∫ p in T,F p) := by
      rw [← hT]
      exact (integral_add_compl hLm hF).symm
    _ = (∫ p in L,F p)+((∫ p in Q,F p)+(∫ p in E,F p)) := by
      rw [← hTeq,setIntegral_union hDisjE hEm hF.integrableOn hF.integrableOn]
    _ = _ := by
      rw [← hQeq,setIntegral_union hDisjH hHm hF.integrableOn hF.integrableOn,hL,hH,hE]
      abel

/-- In the upper closed strip the horizontal and vertical terms may
be integrated separately after the exact four-region partition. -/
theorem integral_shiftHelffer_full_area_eq_closed_strips_with_high_split
    {a b ell h : ℝ} (hEllh : ell ≤ h) {F X Y : ℝ × ℝ → ℂ} (hF : Integrable F) :
    let low := {p : ℝ × ℝ | |p.2| ≤ ell}
    let central := Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}
    let high := Icc a b ×ˢ {y : ℝ | h ≤ |y|}
    let exterior := (Iic a ∪ Ici b) ×ˢ {y : ℝ | ell ≤ |y|}
    IntegrableOn X high → IntegrableOn Y high → (∀ p ∈ high, F p = X p+Y p) →
    (∫ p,F p) = (∫ p in low,F p)+(∫ p in central,F p)+(∫ p in high,X p)+
      (∫ p in high,Y p)+(∫ p in exterior,F p) := by
  intro low central high exterior hX hY hEq
  have hHigh : MeasurableSet high := measurableSet_Icc.prod (isClosed_le continuous_const continuous_abs).measurableSet
  have h := integral_shiftHelffer_full_area_eq_closed_strips (a:=a) (b:=b) hEllh hF
  change (∫ p,F p) = (∫ p in low,F p)+(∫ p in central,F p)+(∫ p in high,F p)+(∫ p in exterior,F p) at h
  rw [h,setIntegral_congr_fun hHigh hEq,integral_add hX hY]
  abel

/-- After the near-axis term is taken with its original kernel, the
retained horizontal term splits into the three closed strips. The
vertical term stays on the whole retained area. -/
theorem integral_shiftHelffer_full_area_eq_closed_strips_with_retained_split
    {a b ell h : ℝ} (hEllh : ell ≤ h) {F X Y : ℝ × ℝ → ℂ} (hF : Integrable F) :
    let low := {p : ℝ × ℝ | |p.2| ≤ ell}
    let retained := {p : ℝ × ℝ | ell ≤ |p.2|}
    let central := Icc a b ×ˢ {y : ℝ | ell ≤ |y| ∧ |y| ≤ h}
    let high := Icc a b ×ˢ {y : ℝ | h ≤ |y|}
    let exterior := (Iic a ∪ Ici b) ×ˢ {y : ℝ | ell ≤ |y|}
    IntegrableOn X retained → IntegrableOn Y retained → (∀ p ∈ retained, F p = X p+Y p) →
    (∫ p,F p) = (∫ p in low,F p)+(∫ p in central,X p)+(∫ p in high,X p)+
      (∫ p in exterior,X p)+(∫ p in retained,Y p) := by
  intro low retained central high exterior hX hY hEq
  have hLowM : MeasurableSet low := (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  have hRetM : MeasurableSet retained := (isClosed_le continuous_const (continuous_abs.comp continuous_snd)).measurableSet
  have hRet : (∫ p in lowᶜ,F p) = ∫ p in retained,F p := by
    apply setIntegral_congr_set
    filter_upwards [ae_abs_height_ne ell] with p hp
    change (¬ |p.2| ≤ ell) ↔ (ell ≤ |p.2|)
    exact ⟨fun h' => (lt_of_not_ge h').le,fun h' => not_le_of_gt (lt_of_le_of_ne h' (Ne.symm hp))⟩
  have hX' : Integrable (retained.indicator X) := (integrable_indicator_iff hRetM).mpr hX
  have hPart := integral_shiftHelffer_full_area_eq_closed_strips (a:=a) (b:=b) hEllh hX'
  rw [integral_indicator hRetM] at hPart
  simp_rw [setIntegral_indicator hRetM] at hPart
  have hNull : volume (low ∩ retained) = 0 := by
    have hBoundary : volume {p : ℝ × ℝ | |p.2| = ell} = 0 := by
      simpa only [not_not] using (ae_iff.1 (ae_abs_height_ne ell))
    exact measure_mono_null (fun _ hp => le_antisymm hp.1 hp.2) hBoundary
  have hSubC : central ⊆ retained := fun _ hp => hp.2.1
  have hSubH : high ⊆ retained := fun _ hp => hEllh.trans hp.2
  have hSubE : exterior ⊆ retained := fun _ hp => hp.2
  rw [Measure.restrict_eq_zero.mpr hNull,integral_zero_measure,zero_add,
    Set.inter_eq_left.mpr hSubC, Set.inter_eq_left.mpr hSubH, Set.inter_eq_left.mpr hSubE] at hPart
  calc
    _ = (∫ p in low,F p)+(∫ p in retained,F p) := by
      rw [← hRet]
      exact (integral_add_compl hLowM hF).symm
    _ = _ := by
      rw [setIntegral_congr_fun hRetM hEq,integral_add hX hY,hPart]
      abel

end LevyProbe
