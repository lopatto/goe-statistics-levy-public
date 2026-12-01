module

public import Gaussian.ClosedCharacteristic
public import Gaussian.Subordination
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-! Continuous boundary values of finite-empirical semicircle subordination. -/

@[expose] public section

noncomputable section

open Filter Set Topology Function
open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- `mgi`: the upper half-plane with its real boundary. -/
abbrev ClosedUpperHalfPlane := {z : ℂ | 0 ≤ z.im}

private def restrictCharacteristic (v : ι → ℝ) (s : ℝ)
    (w : closedCharacteristicDomain v s) : ℂ := characteristic v s w

private theorem continuous_restrictCharacteristic (v : ι → ℝ) {s : ℝ}
    (hs : 0 < s) : Continuous (restrictCharacteristic v s) :=
  continuousOn_iff_continuous_domRestrict.mp (continuousOn_characteristic v hs)

private theorem proper_restrictCharacteristic (v : ι → ℝ) {s : ℝ}
    (hs : 0 < s) : IsProperMap (restrictCharacteristic v s) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_restrictCharacteristic v hs, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  have hImage :
      ((↑) : closedCharacteristicDomain v s → ℂ) ''
        (restrictCharacteristic v s ⁻¹' K) =
        closedCharacteristicDomain v s ∩ characteristic v s ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨⟨x, hx⟩, hKx, rfl⟩
      exact ⟨hx, hKx⟩
    · rintro ⟨hw, hKw⟩
      exact ⟨⟨w, hw⟩, hKw, rfl⟩
  rw [hImage]
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨(continuousOn_characteristic v hs).preimage_isClosed_of_isClosed
    (isClosed_closedCharacteristicDomain v hs) hK.isClosed, ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt s + R, fun w hw => ?_⟩
  have hnorm : ‖w‖ ≤ ‖w - characteristic v s w‖ + ‖characteristic v s w‖ := by
    simpa using norm_add_le (w - characteristic v s w) (characteristic v s w)
  exact hnorm.trans (add_le_add (norm_sub_characteristic_le_sqrt hs hw.1) (hR _ hw.2))

private theorem mem_range_restrictCharacteristic_of_pos (v : ι → ℝ)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.im) :
    z ∈ range (restrictCharacteristic v s) := by
  obtain ⟨m, ⟨hm, hm_eq⟩, _⟩ := freeConv_existsUnique v hs.le hz
  let w := z + (s : ℂ) * m
  have hwi : 0 < w.im := by
    change 0 < (z + (s : ℂ) * m).im
    rw [Complex.add_im, Complex.im_ofReal_mul]
    exact add_pos hz (mul_pos hs hm)
  have hS : stieltjesVector v w = m := by
    simpa [stieltjesVector, w, sub_add_eq_sub_sub] using hm_eq.symm
  have hf : characteristic v s w = z := by
    rw [characteristic, hS]
    exact add_sub_cancel_right _ _
  have hw : w ∈ closedCharacteristicDomain v s :=
    mem_closedCharacteristicDomain_of_upper hs hwi (hf.symm ▸ hz)
  exact ⟨⟨w, hw⟩, hf⟩

private theorem mem_range_restrictCharacteristic (v : ι → ℝ)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.im) :
    z ∈ range (restrictCharacteristic v s) := by
  have hclosed : IsClosed (range (restrictCharacteristic v s)) := by
    simpa only [image_univ] using
      (proper_restrictCharacteristic v hs).isClosedMap univ isClosed_univ
  have ht : Tendsto (fun η : ℝ => z + (η : ℂ) * Complex.I)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 z) := by
    have hc : Continuous (fun η : ℝ => z + (η : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    simpa only [ContinuousWithinAt, Complex.ofReal_zero, zero_mul, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi (0 : ℝ))
  apply hclosed.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with η hη
  apply mem_range_restrictCharacteristic_of_pos v hs
  rw [Complex.add_im, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
    mul_zero, add_zero]
  exact add_pos_of_nonneg_of_pos hz hη

/-- `mgi`: the characteristic map is a homeomorphism from its closed,
pole-free branch to the closed upper half-plane. -/
@[no_expose] def characteristicHomeomorph (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    closedCharacteristicDomain v s ≃ₜ ClosedUpperHalfPlane := by
  let f : closedCharacteristicDomain v s → ClosedUpperHalfPlane := fun w =>
    ⟨restrictCharacteristic v s w, characteristic_im_nonneg w.property⟩
  have hinj : Injective f := by
    intro w w' h
    apply Subtype.ext
    exact characteristic_injOn v hs w.property w'.property (congrArg Subtype.val h)
  have hsurj : Surjective f := by
    intro z
    obtain ⟨w, hw⟩ := mem_range_restrictCharacteristic v hs z.property
    exact ⟨w, Subtype.ext hw⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    ((continuous_restrictCharacteristic v hs).subtype_mk _)
    ((proper_restrictCharacteristic v hs).isClosedMap.codRestrict _)

/-- `mgi`: the displayed homeomorphism evaluates the characteristic map. -/
theorem characteristicHomeomorph_apply (v : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (w : closedCharacteristicDomain v s) :
    (characteristicHomeomorph v hs w : ℂ) = characteristic v s w := by
  unfold characteristicHomeomorph restrictCharacteristic
  rfl

/-- `mgi`: the scalar finite-empirical transform extends to the closed upper half-plane. -/
def stieltjesOnClosedHalfPlane (v : ι → ℝ) {s : ℝ} (hs : 0 < s)
    (z : ClosedUpperHalfPlane) : ℂ :=
  stieltjesVector v ((characteristicHomeomorph v hs).symm z : ℂ)

/-- `mgi`: the selected upper branch is continuous on the closed upper half-plane. -/
theorem continuous_stieltjesOnClosedHalfPlane (v : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (stieltjesOnClosedHalfPlane v hs) := by
  have hc : Continuous (fun w : closedCharacteristicDomain v s => stieltjesVector v w) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_stieltjesVector v hs).mono
        (fun _ (hw : _ ∈ closedCharacteristicDomain v s) => hw.1.2))
  exact hc.comp (characteristicHomeomorph v hs).symm.continuous

omit [Fintype ι] [Nonempty ι] in
/-- `mgi`: a matrix's transform at positive height is the restriction of its closed branch. -/
theorem stieltjesOnClosedHalfPlane_eq_freeStieltjes {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s E η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    stieltjesOnClosedHalfPlane (eigenvalue x) hs
      ⟨(E : ℂ) + (η : ℂ) * Complex.I, by simpa [ClosedUpperHalfPlane, Complex.mul_im] using hη.le⟩ =
      freeStieltjes x s E η := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m := freeStieltjes x s E η
  let z : ClosedUpperHalfPlane := ⟨(E : ℂ) + (η : ℂ) * Complex.I,
    by simpa [ClosedUpperHalfPlane, Complex.mul_im] using hη.le⟩
  let w : ℂ := (z : ℂ) + (s : ℂ) * m
  change stieltjesOnClosedHalfPlane (eigenvalue x) hs z = m
  obtain ⟨hm, hmeq⟩ := freeStieltjes_isSubordination hn x (E := E) hs.le hη
  change 0 < m.im at hm
  change m = traceResolvent x (E + s * m.re) (η + s * m.im) at hmeq
  have him : (z : ℂ).im = η := by simp [z, Complex.mul_im]
  have hw_i : 0 < w.im := by
    change 0 < ((z : ℂ) + (s : ℂ) * m).im
    rw [Complex.add_im, Complex.im_ofReal_mul, him]
    positivity
  have hw_eq : ((E + s * m.re : ℝ) : ℂ) + ((η + s * m.im : ℝ) : ℂ) * Complex.I = w := by
    apply Complex.ext <;>
      simp [w, z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hS : stieltjesVector (eigenvalue x) w = m := by
    rw [traceResolvent_eq_stieltjesVector, hw_eq] at hmeq
    exact hmeq.symm
  have hF : characteristic (eigenvalue x) s w = z := by
    rw [characteristic, hS]
    exact add_sub_cancel_right _ _
  have hw : w ∈ closedCharacteristicDomain (eigenvalue x) s :=
    mem_closedCharacteristicDomain_of_upper hs hw_i (hF.symm ▸ (him.symm ▸ hη))
  have hh : characteristicHomeomorph (eigenvalue x) hs ⟨w, hw⟩ = z :=
    Subtype.ext hF
  unfold stieltjesOnClosedHalfPlane
  rw [← hh, Homeomorph.symm_apply_apply]
  exact hS

omit [Fintype ι] [Nonempty ι] in
/-- `mgi`, `universalityperturbation3`: Biane's scalar boundary result for
the finite empirical measures actually used in Section 3. -/
theorem finiteEmpirical_subordinationBoundary : SubordinationBoundary := by
  intro n x s hn hs
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let axis (E : ℝ) : ClosedUpperHalfPlane := ⟨(E : ℂ), by simp [ClosedUpperHalfPlane]⟩
  let branch (z : ClosedUpperHalfPlane) : ℝ :=
    (stieltjesOnClosedHalfPlane (eigenvalue x) hs z).im / Real.pi
  have hbranch : Continuous branch :=
    (Complex.continuous_im.comp
      (continuous_stieltjesOnClosedHalfPlane (eigenvalue x) hs)).div_const _
  have haxis : Continuous axis := Complex.continuous_ofReal.subtype_mk _
  have hlim (E : ℝ) : Tendsto (fun η => (freeStieltjes x s E η).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (branch (axis E))) := by
    let path (η : ℝ) : ClosedUpperHalfPlane :=
      ⟨(E : ℂ) + ((max η 0 : ℝ) : ℂ) * Complex.I, by
        simp [ClosedUpperHalfPlane, Complex.mul_im]⟩
    have hpath : Continuous path :=
      (continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.max continuous_const)).mul continuous_const)).subtype_mk _
    have hp : path 0 = axis E := by
      apply Subtype.ext
      simp [path, axis]
    have ht : Tendsto (branch ∘ path) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (branch (axis E))) := by
      rw [← hp]
      exact (hbranch.comp hpath).continuousAt.continuousWithinAt
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with η hη
    have hη₀ : 0 < η := hη
    have hpeq : path η = ⟨(E : ℂ) + (η : ℂ) * Complex.I,
        by simpa [ClosedUpperHalfPlane, Complex.mul_im] using hη₀.le⟩ := by
      apply Subtype.ext
      simp [path, max_eq_left hη₀.le]
    dsimp only [Function.comp_apply]
    rw [hpeq]
    unfold branch
    rw [stieltjesOnClosedHalfPlane_eq_freeStieltjes hn x hs hη₀]
  have hdensity (E : ℝ) : freeDensity x s E = branch (axis E) := by
    classical
    let _ : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
    have hex : ∃ r, Tendsto (fun η => (freeStieltjes x s E η).im / Real.pi)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 r) := ⟨branch (axis E), hlim E⟩
    unfold freeDensity
    rw [dite_eq_left hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) (hlim E)
  refine ⟨fun E η hη => existsUnique_subordinationAt hn x (E := E) hs.le hη, ?_, ?_⟩
  · exact (hbranch.comp haxis).congr fun E => (hdensity E).symm
  · intro E
    rw [hdensity]
    exact hlim E

end LevyProbe
