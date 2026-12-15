module

public import G4FourthDistinct
import all Statement
import all G4NextAngular
import all G4FourthDistinct
import all G4CornerMaximum
import all G4ResidualCells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Repeat the same split inside the scaled kite when both angular disks are at one vertex. -/
namespace MelissenStatement.G4Kites

open Set

private noncomputable def dilationHomeomorph (v : Plane) (s : ℝ) (hs : 0 < s) : Plane ≃ₜ Plane where
  toEquiv :=
    { toFun := fun p => AffineMap.lineMap v p s
      invFun := fun p => AffineMap.lineMap v p s⁻¹
      left_inv := fun p => by
        change AffineMap.lineMap v (AffineMap.lineMap v p s) s⁻¹ = p
        rw [dilation_same_center, inv_mul_cancel₀ hs.ne', AffineMap.lineMap_apply_one]
      right_inv := fun p => by
        change AffineMap.lineMap v (AffineMap.lineMap v p s⁻¹) s = p
        rw [dilation_same_center, mul_inv_cancel₀ hs.ne', AffineMap.lineMap_apply_one] }
  continuous_toFun := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  continuous_invFun := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop

/-- The second refinement consists of the same three local cells at scale s. -/
public noncomputable def scaledLocalKiteCell (T : Triangle) (i : Fin 3) (a : Option (Adjacent i)) :
    Set Plane :=
  (fun p => AffineMap.lineMap (T.vertices i) p (cornerScale T i)) '' localKiteCell T i a

public theorem scaledLocalKiteCell_cover (T : Triangle) (i : Fin 3) :
    nextKite T i = ⋃ a, scaledLocalKiteCell T i a := by
  rw [nextKite_eq_homothetic_image, localKiteCell_cover, Set.image_iUnion]
  rfl

public theorem scaledLocalKiteCell_subset (T : Triangle) (i : Fin 3) (a : Option (Adjacent i)) :
    scaledLocalKiteCell T i a ⊆ nextKite T i := by
  rw [nextKite_eq_homothetic_image]
  exact Set.image_mono (localKiteCell_subset T i a)

public theorem scaledLocalKiteCell_closed (T : Triangle) (i : Fin 3) (a : Option (Adjacent i)) :
    IsClosed (scaledLocalKiteCell T i a) :=
  (dilationHomeomorph (T.vertices i) (cornerScale T i) (cornerScale_pos T i)).isClosedMap
    _ (localKiteCell_closed T i a)

private theorem scaled_oldBlocked_subset_new (T : Triangle) (i : Fin 3) :
    (fun p => AffineMap.lineMap (T.vertices i) p (cornerScale T i)) '' oldBlocked T i ⊆
      newBlocked T i i := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
  let s := cornerScale T i
  have hs : 0 < s := cornerScale_pos T i
  fin_cases k
  · have h₀ : p ∈ Metric.closedBall (initialDisk T).center (initialDisk T).radius := by
      simpa [firstTwo] using hk
    have h := (closedBall_dilation_iff (T.vertices i) hs (initialDisk T) p).2 h₀
    rw [dilate_initial_eq_corner] at h
    exact Set.mem_iUnion.mpr ⟨1, by simpa [firstThree] using h⟩
  · have h₁ : p ∈ Metric.closedBall (cornerDisk T i).center (cornerDisk T i).radius := by
      simpa [firstTwo] using hk
    have h : AffineMap.lineMap (T.vertices i) p s ∈
        Metric.closedBall (nextCornerDisk T i).center (nextCornerDisk T i).radius :=
      (closedBall_dilation_iff (T.vertices i) hs (cornerDisk T i) p).2 h₁
    exact Set.mem_iUnion.mpr ⟨2, by simpa [firstThree, thirdAngular] using h⟩

private theorem scaledLocalKiteCell_overlap (T : Triangle) (i : Fin 3) :
    Pairwise fun a b => scaledLocalKiteCell T i a ∩ scaledLocalKiteCell T i b ⊆ newBlocked T i i := by
  intro a b hab x hx
  obtain ⟨u, hu, hux⟩ := hx.1
  obtain ⟨v, hv, hvx⟩ := hx.2
  have he : u = v := dilation_injective (T.vertices i) (cornerScale_pos T i) (hux.trans hvx.symm)
  subst v
  exact scaled_oldBlocked_subset_new T i ⟨u, localKiteCell_overlap T i hab ⟨hu, hv⟩, hux⟩

/-- Replace only the inner kite; keep both original side cells and both other original kites. -/
public abbrev SameFourthIndex (i : Fin 3) :=
  ReplacementIndex (Sum.inr none : ResidualIndex i) (Option (Adjacent i))

public noncomputable def sameFourthCell (T : Triangle) (i : Fin 3) : SameFourthIndex i → Set Plane :=
  replaceCell (residualCell T i) (.inr none) (scaledLocalKiteCell T i)

public theorem sameFourthCell_cover (T : Triangle) (i : Fin 3) :
    T.region = ⋃ a : SameFourthIndex i, sameFourthCell T i a :=
  (residualCell_cover T i).trans
    (replaceCell_cover (residualCell T i) (.inr none) (scaledLocalKiteCell T i) (scaledLocalKiteCell_cover T i))

public theorem sameFourthCell_closed (T : Triangle) (i : Fin 3) (a : SameFourthIndex i) :
    IsClosed (sameFourthCell T i a) :=
  replaceCell_closed _ _ _ (residualCell_closed T i) (scaledLocalKiteCell_closed T i) a

public theorem sameFourthCell_overlap (T : Triangle) (i : Fin 3) :
    Pairwise fun u v : SameFourthIndex i => sameFourthCell T i u ∩ sameFourthCell T i v ⊆
      newBlocked T i i :=
  replaceCell_overlap _ _ _ (oldBlocked_subset_new T i i) (scaledLocalKiteCell_subset T i)
    (residualCell_overlap_blocked T i) (scaledLocalKiteCell_overlap T i)

public theorem fourth_after_same_one_cell {T : Triangle} {d : Disc} (i : Fin 3)
    (hf : FitsAfter T (firstThree T i i) d) :
    ∃ a : SameFourthIndex i, Metric.closedBall d.center d.radius ⊆ sameFourthCell T i a :=
  fitsAfter_one_closed_cell_of_overlaps hf (sameFourthCell T i)
    (sameFourthCell_closed T i) (sameFourthCell_cover T i).le (sameFourthCell_overlap T i)

private theorem undilate_same_child {T : Triangle} {d : Disc} (i : Fin 3) (a : Option (Adjacent i))
    (hf : FitsAfter T (firstThree T i i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ scaledLocalKiteCell T i a) :
    ∃ e : Disc, d = dilateDisk (T.vertices i) (cornerScale T i) (cornerScale_pos T i) e ∧
      FitsAfter T (firstTwo T i) e ∧ Metric.closedBall e.center e.radius ⊆ localKiteCell T i a := by
  obtain ⟨e, hde, he, _⟩ := undilate_of_nextKite i (fits_firstTwo_of_firstThree i i hf)
    (hc.trans (scaledLocalKiteCell_subset T i a))
  have hcell : Metric.closedBall e.center e.radius ⊆ localKiteCell T i a := by
    intro x hx
    have h := (closedBall_dilation_iff (T.vertices i) (cornerScale_pos T i) e x).2 hx
    rw [← hde] at h
    obtain ⟨y, hy, heq⟩ := hc h
    exact (dilation_injective (T.vertices i) (cornerScale_pos T i) heq) ▸ hy
  have hover : (nextCornerDisk T i).Nonoverlap d := by
    simpa [firstThree, thirdAngular] using hf.2 (2 : Fin 3)
  rw [nextCornerDisk, hde, nonoverlap_dilation_iff] at hover
  refine ⟨e, hde, ⟨he.1, fun k => ?_⟩, hcell⟩
  fin_cases k
  · exact he.2 (0 : Fin 1)
  · exact hover

public noncomputable def thirdCornerDisk (T : Triangle) (i : Fin 3) : Disc :=
  dilateDisk (T.vertices i) (cornerScale T i) (cornerScale_pos T i) (nextCornerDisk T i)

public theorem thirdCornerDisk_radius (T : Triangle) (i : Fin 3) :
    (thirdCornerDisk T i).radius = (initialDisk T).radius * cornerScale T i ^ 3 := by
  change cornerScale T i * (nextCornerDisk T i).radius = _
  rw [nextCornerDisk_radius]
  ring

public theorem thirdCornerDisk_in_scaled_kite (T : Triangle) (i : Fin 3) :
    Metric.closedBall (thirdCornerDisk T i).center (thirdCornerDisk T i).radius ⊆
      scaledLocalKiteCell T i none := by
  rw [thirdCornerDisk, closedBall_dilation_image]
  exact Set.image_mono (nextCornerDisk_in_nextKite T i)

private theorem thirdCornerDisk_nonoverlap_initial (T : Triangle) (i : Fin 3) :
    (initialDisk T).Nonoverlap (thirdCornerDisk T i) := by
  let R := (initialDisk T).radius
  let s := cornerScale T i
  let B := cornerLength T i
  have hs : 0 < s := cornerScale_pos T i
  have hR : 0 < R := (initialDisk T).radius_pos
  have h₁ : s ≤ 1 := (cornerScale_lt_one T i).le
  have hs₂ : s*s ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left h₁ hs.le, h₁]
  have hs₃ : s*s*s ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right hs₂ hs.le, h₁]
  have hB : (1-s)*B = R+R*s := by nlinarith only [cornerScale_mul T i]
  apply (disk_nonoverlap_iff _ _).2
  rw [thirdCornerDisk_radius]
  change R + R*s^3 ≤ dist (initialDisk T).center
    (AffineMap.lineMap (T.vertices i) (AffineMap.lineMap (T.vertices i)
      (AffineMap.lineMap (T.vertices i) (initialDisk T).center s) s) s)
  rw [dilation_same_center, dilation_same_center, dist_right_lineMap, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs₃)]
  change R + R*s^3 ≤ (1-s*s*s)*B
  calc
    R + R*s^3 ≤ (1+s+s^2)*(R+R*s) := by
      nlinarith only [mul_nonneg hR.le hs.le, mul_nonneg hR.le (sq_nonneg s)]
    _ = (1+s+s^2)*((1-s)*B) := by rw [hB]
    _ = _ := by ring

public theorem thirdCornerDisk_fits (T : Triangle) (i : Fin 3) :
    FitsAfter T (firstThree T i i) (thirdCornerDisk T i) := by
  have hC : (cornerDisk T i).Nonoverlap (thirdCornerDisk T i) := by
    rw [← dilate_initial_eq_corner T i, thirdCornerDisk, nonoverlap_dilation_iff]
    exact nextCornerDisk_nonoverlap_initial T i
  have hN : (nextCornerDisk T i).Nonoverlap (thirdCornerDisk T i) := by
    rw [thirdCornerDisk]
    change (dilateDisk (T.vertices i) (cornerScale T i) (cornerScale_pos T i) (cornerDisk T i)).Nonoverlap _
    rw [nonoverlap_dilation_iff]
    exact nextCornerDisk_nonoverlap_corner T i
  refine ⟨(thirdCornerDisk_in_scaled_kite T i).trans ((scaledLocalKiteCell_subset T i none).trans
    ((nextKite_subset T i).trans ?_)), fun k => ?_⟩
  · rw [(actualData T).kite_cover T]
    exact subset_iUnion ((actualData T).kite T) i
  · fin_cases k
    · exact thirdCornerDisk_nonoverlap_initial T i
    · exact hC
    · simpa [firstThree, thirdAngular] using hN

public theorem radius_le_thirdCorner_of_scaled_cell {T : Triangle} {d : Disc} (i : Fin 3)
    (hf : FitsAfter T (firstThree T i i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ scaledLocalKiteCell T i none) :
    d.radius ≤ (thirdCornerDisk T i).radius ∧
      (d.radius = (thirdCornerDisk T i).radius → d = thirdCornerDisk T i) := by
  obtain ⟨e, rfl, he, hcell⟩ := undilate_same_child i none hf hc
  have h := radius_le_nextCorner_of_cell i he hcell
  have hs := cornerScale_pos T i
  refine ⟨mul_le_mul_of_nonneg_left h.1 hs.le, fun heq => ?_⟩
  have heq' : cornerScale T i * e.radius = cornerScale T i * (nextCornerDisk T i).radius := heq
  have hex := h.2 (mul_left_cancel₀ hs.ne' heq')
  rw [hex]
  rfl

/-- Bound for an actual disk in a newly formed side cell, in the original units. -/
public theorem radius_le_scaled_side_gap {T : Triangle} {d : Disc} (i : Fin 3) (j : Adjacent i)
    (hf : FitsAfter T (firstThree T i i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ scaledLocalKiteCell T i (some j)) :
    d.radius ≤ cornerScale T i * (actualTrapezoid T i j).gapRadius := by
  obtain ⟨e, rfl, he, hcell⟩ := undilate_same_child i (some j) hf hc
  exact mul_le_mul_of_nonneg_left (radius_le_actual_side_gap T i j he hcell) (cornerScale_pos T i).le

public theorem unchangedCorner_fits_after_same {T : Triangle} {i k : Fin 3} (h : k ≠ i) :
    FitsAfter T (firstThree T i i) (cornerDisk T k) := by
  have hf := unchangedCorner_fits T h
  have hi := (cornerDisk_fits T k).2 (0 : Fin 1)
  have hh := nonoverlap_distinct_initial_kites T h (cornerDisk_in_own_kite T k)
    ((nextCornerDisk_in_nextKite T i).trans (nextKite_subset T i)) hi.symm
  have hh' : (nextCornerDisk T i).Nonoverlap (cornerDisk T k) := hh.symm
  refine ⟨hf.1, fun l => ?_⟩
  fin_cases l
  · simpa [firstThree, firstTwo] using hf.2 (0 : Fin 2)
  · simpa [firstThree, firstTwo] using hf.2 (1 : Fin 2)
  · simpa [firstThree, thirdAngular] using hh'

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.scaledLocalKiteCell_cover
#print axioms MelissenStatement.G4Kites.sameFourthCell_cover
#print axioms MelissenStatement.G4Kites.sameFourthCell_overlap
#print axioms MelissenStatement.G4Kites.fourth_after_same_one_cell
#print axioms MelissenStatement.G4Kites.thirdCornerDisk_radius
#print axioms MelissenStatement.G4Kites.thirdCornerDisk_fits
#print axioms MelissenStatement.G4Kites.radius_le_thirdCorner_of_scaled_cell
#print axioms MelissenStatement.G4Kites.radius_le_scaled_side_gap
#print axioms MelissenStatement.G4Kites.unchangedCorner_fits_after_same
