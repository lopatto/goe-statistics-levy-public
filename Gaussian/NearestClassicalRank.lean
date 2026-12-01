module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Ring.Parity

/-! Selecting a classical label near the fixed energy. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The rank grid with a common offset has mesh `1/N`, for both the integer
and half-integer conventions in the positive-size spectra. -/
theorem exists_fin_rank_offset_gap_le_inv {n : ℕ} (hn : 0 < n) {offset p : ℝ}
    (hLo : offset/(n : ℝ) ≤ p) (hHi : p ≤ ((n : ℝ)-1+offset)/(n : ℝ)) :
    ∃ i : Fin n, 0 ≤ p-((i : ℝ)+offset)/(n : ℝ) ∧
      p-((i : ℝ)+offset)/(n : ℝ) ≤ (n : ℝ)⁻¹ := by
  let N := (n : ℝ)
  let y := N*p-offset
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hy₀ : 0 ≤ y := by
    have h := (div_le_iff₀ hN).mp hLo
    dsimp only [y, N]
    nlinarith only [h]
  have hyN : y < N := by
    have h := (le_div_iff₀ hN).mp hHi
    dsimp only [y, N]
    nlinarith only [h]
  let j := ⌊y⌋₊
  have hj : j < n := (Nat.floor_lt hy₀).mpr hyN
  let i : Fin n := ⟨j,hj⟩
  have hFloor : (j : ℝ) ≤ y := Nat.floor_le hy₀
  have hPlus : y < (j : ℝ)+1 := Nat.lt_floor_add_one y
  refine ⟨i, ?_, ?_⟩
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hN).mpr
    change (j : ℝ)+offset ≤ p*N
    dsimp only [y] at hFloor
    nlinarith only [hFloor]
  · change p-((j : ℝ)+offset)/N ≤ N⁻¹
    rw [← one_div]
    apply (le_div_iff₀ hN).mpr
    have hEq : (p-((j : ℝ)+offset)/N)*N = p*N-((j : ℝ)+offset) := by
      field_simp [hN.ne']
    rw [hEq]
    dsimp only [y] at hPlus
    nlinarith only [hPlus]

/-- A lower CDF slope on a neighborhood converts the rank-grid error at
its center to a distance bound for the quantile, with sufficient margin at
both endpoints. -/
theorem abs_sInf_cumulativeRank_sub_le_of_local_slope {F : ℝ → ℝ} (hMono : Monotone F)
    {E p d c e : ℝ} (hd : 0 ≤ d) (hSlack : e < c*d)
    (hRank : |F E-p| ≤ e)
    (hLocal : ∀ u ∈ Icc (E-d) (E+d), ∀ v ∈ Icc (E-d) (E+d), u ≤ v → c*(v-u) ≤ F v-F u) :
    |sInf {u : ℝ | p ≤ F u}-E| ≤ d := by
  let S := {u : ℝ | p ≤ F u}
  have hl : E-d ≤ E := sub_le_self _ hd
  have hr : E ≤ E+d := le_add_of_nonneg_right hd
  have hL := hLocal (E-d) (left_mem_Icc.mpr (hl.trans hr)) E ⟨hl,hr⟩ hl
  have hR := hLocal E ⟨hl,hr⟩ (E+d) (right_mem_Icc.mpr (hl.trans hr)) hr
  have hBelowMass : F (E-d) < p := by
    rw [sub_sub_cancel] at hL
    linarith only [hL,hSlack,(abs_le.mp hRank).2]
  have hAboveMass : p ≤ F (E+d) := by
    rw [add_sub_cancel_left] at hR
    linarith only [hR,hSlack,(abs_le.mp hRank).1]
  have hBelow : E-d ∈ lowerBounds S := by
    intro u hu
    by_contra! h
    have hle : p ≤ F u := hu
    exact (not_le_of_gt hBelowMass) (hle.trans (hMono h.le))
  have hNonempty : S.Nonempty := ⟨E+d,hAboveMass⟩
  have hLeft : E-d ≤ sInf S := le_csInf hNonempty hBelow
  have hRight : sInf S ≤ E+d := csInf_le ⟨E-d,hBelow⟩ hAboveMass
  change |sInf S-E| ≤ d
  exact abs_le.mpr ⟨by linarith only [hLeft], by linarith only [hRight]⟩

/-- `universalityperturbation2`: with one full rank cell of local mass on
each side, some classical label lies within the specified energy distance.
The offset may be one or one half, as in LSY v4 (2.28)–(2.29). -/
theorem exists_classical_rank_near_energy_of_local_slope {n : ℕ} (hn : 0 < n)
    {F : ℝ → ℝ} (hMono : Monotone F) (hRange : ∀ u, F u ∈ Icc (0 : ℝ) 1)
    {offset E d c : ℝ} (hOff : offset ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hSlack : (n : ℝ)⁻¹ < c*d)
    (hLocal : ∀ u ∈ Icc (E-d) (E+d), ∀ v ∈ Icc (E-d) (E+d), u ≤ v → c*(v-u) ≤ F v-F u) :
    ∃ i : Fin n, |sInf {u : ℝ | ((i : ℝ)+offset)/(n : ℝ) ≤ F u}-E| ≤ d := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : E-d ≤ E := sub_le_self _ hd
  have hr : E ≤ E+d := le_add_of_nonneg_right hd
  have hL := hLocal (E-d) (left_mem_Icc.mpr (hl.trans hr)) E ⟨hl,hr⟩ hl
  have hR := hLocal E ⟨hl,hr⟩ (E+d) (right_mem_Icc.mpr (hl.trans hr)) hr
  rw [sub_sub_cancel] at hL
  rw [add_sub_cancel_left] at hR
  have hLo : offset/(n : ℝ) ≤ F E := by
    have h := div_le_div_of_nonneg_right hOff.2 hN.le
    rw [one_div] at h
    exact h.trans (by linarith only [hSlack,hL,(hRange (E-d)).1])
  have hHi : F E ≤ ((n : ℝ)-1+offset)/(n : ℝ) := by
    calc
      _ ≤ 1-(n : ℝ)⁻¹ := by linarith only [hSlack,hR,(hRange (E+d)).2]
      _ = ((n : ℝ)-1)/(n : ℝ) := by field_simp [hN.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right hOff.1) hN.le
  obtain ⟨i,hi₀,hi⟩ := exists_fin_rank_offset_gap_le_inv hn hLo hHi
  exact ⟨i, abs_sInf_cumulativeRank_sub_le_of_local_slope hMono hd hSlack
    (by rwa [abs_of_nonneg hi₀]) hLocal⟩

/-- The zero-based center `(N-1)/2` has rank exactly one half for both
parities, including the odd-size half-step convention. -/
theorem central_classical_rank_eq_one_half {n : ℕ} (hn : 0 < n) :
    let i : Fin n := ⟨(n-1)/2,by omega⟩
    ((i : ℝ)+(if Even n then 1 else 1/2))/(n : ℝ) = 1/2 := by
  intro i
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (div_eq_iff hN.ne').mpr
  by_cases he : Even n
  · have hParity := Nat.even_iff.mp he
    have hM : 2*i.val+2 = n := by dsimp only [i]; omega
    have hM' : 2*(i : ℝ)+2 = (n : ℝ) := by exact_mod_cast hM
    rw [ite_eq_left he]
    linarith only [hM']
  · have hParity := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    have hM : 2*i.val+1 = n := by dsimp only [i]; omega
    have hM' : 2*(i : ℝ)+1 = (n : ℝ) := by exact_mod_cast hM
    rw [ite_eq_right he]
    linarith only [hM']

end LevyProbe
