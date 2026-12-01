module

public import Gaussian.DysonPaddedCentralRanks
public import Gaussian.InterpolationInitialPoissonLower
public import Gaussian.StieltjesVerticalPoisson

/-! Lower Poisson anchors for the actual enlarged mixed start with arbitrary remote ghosts. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The centered canonical middle rank of an enlarged (2N-1) array. -/
def dysonPaddedMiddle (n : ℕ) : Fin (2*n+1) := ⟨n,by omega⟩

theorem dysonPaddedRank_self_eq_middle {n : ℕ} (i : Fin (n+1)) :
    dysonPaddedRank i i = dysonPaddedMiddle n :=
  Fin.ext (dysonPaddedRank_center i)

/-- Only reference particles inside the rank envelope certified by the
first input's local Poisson count are used. These ranks remain genuine
native GOE ranks after padding, even when the original centers differ. -/
theorem dysonPaddedLocalEnvelope_of_centerPoisson {n r : ℕ}
    {x : Fin (2*n+1) → ℝ} (hx : Monotone x) (center : Fin (n+1))
    (hLeft : r ≤ center.val) (hRight : center.val+r ≤ n)
    (outer gap : ℝ) (y : Fin (n+1) → ℝ)
    {η D U B e : ℝ} (hη : 0 < η) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hCenter : |x (dysonPaddedMiddle n)| ≤ D*η)
    (hXUpper : (stieltjesVector x ⟨0,D*η⟩).im ≤ U)
    (hRadius : 2*(D*η)*U*((2*n+1:ℕ):ℝ) ≤ (r:ℝ))
    (hNative : ∀ i : Fin (n+1),
      |y i| ≤ B*(|(i.val:ℝ)-(center.val:ℝ)|/((n+1:ℕ):ℝ)+e)) :
    ∀ j : Fin (2*n+1), |x j| ≤ D*η →
      |dysonPaddedEnergyScale n*dysonPaddedStart center outer gap y j| ≤
        B*(|(j.val:ℝ)-(n:ℝ)|/((2*n+1:ℕ):ℝ)+dysonPaddedEnergyScale n*e) := by
  intro j hj
  let a := dysonPaddedEnergyScale n
  let m := ((2*n+1:ℕ):ℝ)
  let N := ((n+1:ℕ):ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hDη : 0 < D*η := mul_pos (zero_lt_one.trans_le hD) hη
  have hRank := abs_rank_sub_div_le_of_finiteVector_centerPoisson_upper hx hDη hj hCenter hXUpper
  change |(j.val:ℝ)-(n:ℝ)|/m ≤ 2*(D*η)*U at hRank
  have hR := ((div_le_iff₀ hm).1 hRank).trans hRadius
  have hRZ : |(j.val:ℤ)-(n:ℤ)| ≤ (r:ℤ) := by
    exact_mod_cast hR
  obtain ⟨i,hi,hOffset⟩ := exists_dysonPaddedRank_of_signed_offset center hLeft hRight j hRZ
  have hiOffset : ((i.val:ℝ)-(center.val:ℝ)) = ((j.val:ℝ)-(n:ℝ)) := by exact_mod_cast hOffset
  have ha := dysonPaddedEnergyScale_pos n
  have hScale : a/N = m⁻¹ := by
    dsimp [a,m,N,dysonPaddedEnergyScale]
    have hm₀ : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
    have hN₀ : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    field_simp
  rw [← hi,dysonPaddedStart_native,hi]
  rw [abs_mul,abs_of_pos ha]
  calc
    _ ≤ a*(B*(|(i.val:ℝ)-(center.val:ℝ)|/N+e)) :=
      mul_le_mul_of_nonneg_left (hNative i) ha.le
    _ = B*(|(j.val:ℝ)-(n:ℝ)|/m+a*e) := by
      rw [hiOffset]
      change a*(B*(|(j.val:ℝ)-(n:ℝ)|/N+e)) = _
      calc
        _ = B*((a/N)*|(j.val:ℝ)-(n:ℝ)|+a*e) := by ring
        _ = _ := by rw [hScale,div_eq_mul_inv,mul_comm m⁻¹]

/-- Broad lower Poisson anchors hold in the padded system up to any
fixed top height. Only genuinely native reference ranks at the smaller
heights enter the lower-count argument. -/
theorem im_dysonPaddedAffineInitial_ge_of_native_anchor {n r : ℕ}
    {x : Fin (2*n+1) → ℝ} (hx : Monotone x) (center : Fin (n+1))
    (hLeft : r ≤ center.val) (hRight : center.val+r ≤ n)
    (outer gap : ℝ) (y : Fin (n+1) → ℝ)
    {α G η₀ H D U c B e : ℝ} (hα : α ∈ Icc (0:ℝ) 1)
    (hG : 0 < G) (hGη : G ≤ η₀) (hηH : η₀ ≤ H)
    (hD : 1 ≤ D) (hU : 0 ≤ U) (hc : 0 < c) (hB : 0 ≤ B)
    (he : dysonPaddedEnergyScale n*e ≤ G)
    (hCenter : |x (dysonPaddedMiddle n)| ≤ D*G)
    (hXLow : ∀ η ∈ Icc G η₀, c ≤ (stieltjesVector x ⟨0,η⟩).im)
    (hXUpper : ∀ η ∈ Icc G η₀, (stieltjesVector x ⟨0,D*η⟩).im ≤ U)
    (hRadius : 2*(D*η₀)*U*((2*n+1:ℕ):ℝ) ≤ (r:ℝ)) (hTail : 2*U/D ≤ c/2)
    (hNative : ∀ i : Fin (n+1),
      |y i| ≤ B*(|(i.val:ℝ)-(center.val:ℝ)|/((n+1:ℕ):ℝ)+e)) :
    let a := dysonPaddedEnergyScale n
    let Y (i : Fin (2*n+1)) := a*dysonPaddedStart center outer gap y i
    let Z := affineSpectralPosition x (fun i => Y i-x i) α
    let R := max D (B*(2*D*U+1))
    ∀ h ∈ Icc G H, η₀*(c/(2*(R^2+1)))/H ≤ (stieltjesVector Z ⟨0,h⟩).im := by
  intro a Y Z R h hh
  have hLow (η : ℝ) (hη : η ∈ Icc G η₀) : c/(2*(R^2+1)) ≤ (stieltjesVector Z ⟨0,η⟩).im := by
    have hEtaPos := hG.trans_le hη.1
    have hD₀ : 0 ≤ D := zero_le_one.trans hD
    have hRad : 2*(D*η)*U*((2*n+1:ℕ):ℝ) ≤ (r:ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη.2 hD₀) zero_le_two) hU)
        (Nat.cast_nonneg _)).trans hRadius
    have hCe := hCenter.trans (mul_le_mul_of_nonneg_left hη.1 hD₀)
    have hLocal := dysonPaddedLocalEnvelope_of_centerPoisson hx center hLeft hRight outer gap y
      hEtaPos hD hB hCe (hXUpper η hη) hRad hNative
    exact im_stieltjesVector_affineInitial_ge_of_local_rank_envelope hx (dysonPaddedMiddle n)
      hEtaPos hD hU hc hB hα.1 hα.2 (he.trans hη.1) hCe hLocal
      (hXLow η hη) (hXUpper η hη) hTail
  have hPos : 0 < η₀ := hG.trans_le hGη
  have hHP : 0 < H := hPos.trans_le hηH
  have hC : 0 ≤ c/(2*(R^2+1)) := by positivity
  rcases le_or_gt h η₀ with hSmall | hBig
  · have hScale : η₀*(c/(2*(R^2+1)))/H ≤ c/(2*(R^2+1)) := by
      apply (div_le_iff₀ hHP).2
      calc
        _ ≤ H*(c/(2*(R^2+1))) := mul_le_mul_of_nonneg_right hηH hC
        _ = _ := mul_comm _ _
    exact hScale.trans (hLow h ⟨hh.1,hSmall⟩)
  · exact im_stieltjesVector_ge_of_height_anchor Z 0 hPos hBig.le hh.2 hC (hLow η₀ ⟨hGη,le_rfl⟩)

end LevyProbe
