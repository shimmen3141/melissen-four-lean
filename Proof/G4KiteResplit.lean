module

public import G4KiteBands
import all Statement
import all G4KiteBands
import all G4InitialKites
import all G4CornerMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The actual closed residual cells after the incircle and a corner disk. -/
namespace MelissenStatement.G4Kites

open Set Finset

public noncomputable def nextKite (T : Triangle) (i : Fin 3) : Set Plane :=
  ⋃ j : Adjacent i, halfBand T i j.val 0 (cornerScale T i)

public noncomputable def sideGapCell (T : Triangle) (i : Fin 3) (j : Adjacent i) : Set Plane :=
  halfBand T i j.val (cornerScale T i) 1

public noncomputable def newContact (T : Triangle) (i j : Fin 3) : Plane :=
  AffineMap.lineMap (T.vertices i) (contact T j) (cornerScale T i)

public theorem nextKite_closed (T : Triangle) (i : Fin 3) : IsClosed (nextKite T i) :=
  isClosed_iUnion_of_finite fun j => halfBand_closed T i j.val 0 (cornerScale T i)

public theorem sideGapCell_closed (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    IsClosed (sideGapCell T i j) := halfBand_closed T i j.val (cornerScale T i) 1

private theorem halfBand_mono (T : Triangle) (i j : Fin 3) {l u l' u' : ℝ}
    (hl : l' ≤ l) (hu : u ≤ u') : halfBand T i j l u ⊆ halfBand T i j l' u' := by
  rintro p ⟨v, ⟨ha, hb, hlo, hhi⟩, rfl⟩
  exact ⟨v, ⟨ha, hb, hl.trans hlo, hhi.trans hu⟩, rfl⟩

public theorem nextKite_subset (T : Triangle) (i : Fin 3) :
    nextKite T i ⊆ (actualData T).kite T i := by
  rw [kite_eq_halfBands]
  exact iUnion_mono fun j => halfBand_mono T i j.val le_rfl (cornerScale_lt_one T i).le

public theorem sideGapCell_subset (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    sideGapCell T i j ⊆ (actualData T).kite T i := by
  rw [kite_eq_halfBands]
  exact (halfBand_mono T i j.val (cornerScale_pos T i).le le_rfl).trans
    (subset_iUnion (fun k : Adjacent i => halfBand T i k.val 0 1) j)

/-- One inner kite and the two side bands cover exactly the original closed kite. -/
public theorem kite_resplit_cover (T : Triangle) (i : Fin 3) :
    (actualData T).kite T i = nextKite T i ∪ ⋃ j : Adjacent i, sideGapCell T i j := by
  apply Set.Subset.antisymm
  · rw [kite_eq_halfBands]
    intro p hp
    obtain ⟨j, ⟨v, hv, rfl⟩⟩ := Set.mem_iUnion.mp hp
    by_cases hs : v.1 + v.2 ≤ cornerScale T i
    · exact Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨v, ⟨hv.1, hv.2.1, hv.2.2.1, hs⟩, rfl⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨v, ⟨hv.1, hv.2.1, le_of_not_ge hs, hv.2.2.2⟩, rfl⟩⟩)
  · exact union_subset (nextKite_subset T i) (iUnion_subset (sideGapCell_subset T i))

private theorem halfPoint_scale (T : Triangle) (i j : Fin 3) (s a b : ℝ) :
    halfPoint T i j (s * a) (s * b) =
      AffineMap.lineMap (T.vertices i) (halfPoint T i j a b) s := by
  simp only [halfPoint, AffineMap.lineMap_apply_module]
  module

/-- The inner cell is exactly the original kite scaled about the chosen vertex. -/
public theorem nextKite_eq_homothetic_image (T : Triangle) (i : Fin 3) :
    nextKite T i = (fun x => AffineMap.lineMap (T.vertices i) x (cornerScale T i)) ''
      (actualData T).kite T i := by
  let s := cornerScale T i
  have hs : 0 < s := cornerScale_pos T i
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨j, ⟨⟨a, b⟩, ⟨ha, hb, _, hab⟩, rfl⟩⟩ := Set.mem_iUnion.mp hp
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change a + b ≤ s at hab
    refine ⟨halfPoint T i j.val (a / s) (b / s), ?_, ?_⟩
    · rw [kite_eq_halfBands]
      refine Set.mem_iUnion.mpr ⟨j, ⟨(a / s, b / s), ?_, rfl⟩⟩
      exact ⟨div_nonneg ha hs.le, div_nonneg hb hs.le,
        add_nonneg (div_nonneg ha hs.le) (div_nonneg hb hs.le),
        by simpa only [← add_div] using (div_le_one hs).mpr hab⟩
    · change AffineMap.lineMap (T.vertices i) (halfPoint T i j.val (a / s) (b / s)) s =
        halfPoint T i j.val a b
      rw [← halfPoint_scale, mul_comm s (a / s), div_mul_cancel₀ _ hs.ne',
        mul_comm s (b / s), div_mul_cancel₀ _ hs.ne']
  · rintro p ⟨q, hq, rfl⟩
    rw [kite_eq_halfBands] at hq
    obtain ⟨j, ⟨⟨a, b⟩, ⟨ha, hb, hlo, hhi⟩, rfl⟩⟩ := Set.mem_iUnion.mp hq
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change a + b ≤ 1 at hhi
    refine Set.mem_iUnion.mpr ⟨j, ⟨(s*a, s*b), ?_, halfPoint_scale T i j.val s a b⟩⟩
    exact ⟨mul_nonneg hs.le ha, mul_nonneg hs.le hb,
      add_nonneg (mul_nonneg hs.le ha) (mul_nonneg hs.le hb), by
        change s * a + s * b ≤ s
        rw [← mul_add]
        exact mul_le_of_le_one_right hs.le hhi⟩

private theorem halfPoint_contact (T : Triangle) (i j : Fin 3) (s : ℝ) :
    halfPoint T i j s 0 = AffineMap.lineMap (T.vertices i) (contact T j) s := by
  simp only [halfPoint, AffineMap.lineMap_apply_module]
  module

private theorem halfPoint_axis (T : Triangle) (i j : Fin 3) (s : ℝ) :
    halfPoint T i j 0 s = AffineMap.lineMap (T.vertices i) (initialDisk T).center s := by
  simp only [halfPoint, AffineMap.lineMap_apply_module]
  module

private theorem on_new_spoke (T : Triangle) (i j : Fin 3) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = cornerScale T i) :
    halfPoint T i j a b ∈ segment ℝ (newContact T i j) (cornerDisk T i).center := by
  let s := cornerScale T i
  have hs : 0 < s := cornerScale_pos T i
  let t := b / s
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb hs.le, (div_le_one hs).mpr (by linarith only [ha, h])⟩
  have hb' : t * s = b := div_mul_cancel₀ _ hs.ne'
  have ha' : (1 - t) * s = a := by nlinarith only [hb', h]
  have hex : halfPoint T i j ((1 - t)*s) (t*s) =
      AffineMap.lineMap (halfPoint T i j s 0) (halfPoint T i j 0 s) t := by
    simp only [halfPoint, AffineMap.lineMap_apply_module]
    module
  rw [ha', hb', halfPoint_contact, halfPoint_axis] at hex
  rw [segment_eq_image_lineMap]
  exact ⟨t, ht, hex.symm⟩

private theorem on_center_segment (T : Triangle) (i j : Fin 3) {b : ℝ}
    (hlo : cornerScale T i ≤ b) (hhi : b ≤ 1) :
    halfPoint T i j 0 b ∈ segment ℝ (cornerDisk T i).center (initialDisk T).center := by
  let s := cornerScale T i
  let t := (b - s) / (1 - s)
  have hs : 0 < 1 - s := sub_pos.mpr (cornerScale_lt_one T i)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hlo) hs.le, (div_le_one hs).mpr (by linarith only [hhi])⟩
  have ht' : t * (1 - s) = b - s := div_mul_cancel₀ _ hs.ne'
  have hb : (1 - t) * s + t = b := by nlinarith only [ht']
  have hex : halfPoint T i j 0 ((1 - t) * s + t) =
      AffineMap.lineMap (halfPoint T i j 0 s) (initialDisk T).center t := by
    simp only [halfPoint, AffineMap.lineMap_apply_module]
    module
  rw [hb, halfPoint_axis T i j s] at hex
  rw [segment_eq_image_lineMap]
  exact ⟨t, ht, hex.symm⟩

private theorem newContact_dist (T : Triangle) (i j : Fin 3) :
    dist (newContact T i j) (cornerDisk T i).center = (cornerDisk T i).radius := by
  let s := cornerScale T i
  change dist (AffineMap.lineMap (T.vertices i) (contact T j) s)
    (AffineMap.lineMap (T.vertices i) (initialDisk T).center s) = (initialDisk T).radius * s
  rw [dist_eq_norm, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  have h : ((1-s) • T.vertices i + s • contact T j) -
      ((1-s) • T.vertices i + s • (initialDisk T).center) =
      s • (contact T j - (initialDisk T).center) := by module
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (cornerScale_pos T i).le, ← dist_eq_norm, dist_comm]
  have hR : dist (initialDisk T).center (contact T j) = (initialDisk T).radius :=
    (asSimplex T).dist_incenter j
  rw [hR, mul_comm]

private theorem new_spoke_covered (T : Triangle) (i j : Fin 3) :
    segment ℝ (newContact T i j) (cornerDisk T i).center ⊆
      Metric.closedBall (cornerDisk T i).center (cornerDisk T i).radius := by
  rw [segment_symm]
  exact G4Cells.radial_segment_covered _ (Metric.mem_closedBall.mpr (newContact_dist T i j).le)

private theorem center_segment_covered (T : Triangle) (i : Fin 3) :
    segment ℝ (cornerDisk T i).center (initialDisk T).center ⊆
      Metric.closedBall (initialDisk T).center (initialDisk T).radius ∪
      Metric.closedBall (cornerDisk T i).center (cornerDisk T i).radius := by
  rw [segment_symm]
  exact G4Cells.tangent_centres_segment_covered (initialDisk T) (cornerDisk T i) (cornerDisk_dist_incircle T i)

/-- The inner and side cells can meet only on one new radial spoke. -/
public theorem next_meet_side (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    nextKite T i ∩ sideGapCell T i j ⊆
      segment ℝ (newContact T i j.val) (cornerDisk T i).center := by
  intro p hp
  obtain ⟨k, ⟨⟨a, b⟩, ⟨ha, _, _, hhi⟩, he⟩⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨⟨A, B⟩, ⟨hA, hB, hlo, _⟩, hE⟩ := hp.2
  change halfPoint T i k.val a b = p at he
  change halfPoint T i j.val A B = p at hE
  change 0 ≤ a at ha
  change 0 ≤ A at hA
  change 0 ≤ B at hB
  change a + b ≤ cornerScale T i at hhi
  change cornerScale T i ≤ A + B at hlo
  rw [← hE]
  by_cases h : k = j
  · subst k
    obtain ⟨haa, hbb⟩ := halfPoint_injective T j.property (he.trans hE.symm)
    exact on_new_spoke T i j.val hA hB (by linarith only [hlo, hhi, haa, hbb])
  · have hk : k.val ≠ j.val := fun hkj => h (Subtype.ext hkj)
    obtain ⟨h0, hO, hb⟩ := opposite_halfPoint_eq T k.property j.property hk ha hA (he.trans hE.symm)
    exact on_new_spoke T i j.val hA hB (by linarith only [hlo, hhi, h0, hO, hb])

/-- The two side cells can meet only on the line segment between the two disk centers. -/
public theorem side_meet_side (T : Triangle) (i : Fin 3) {j k : Adjacent i} (hjk : j ≠ k) :
    sideGapCell T i j ∩ sideGapCell T i k ⊆
      segment ℝ (cornerDisk T i).center (initialDisk T).center := by
  intro p hp
  obtain ⟨⟨a, b⟩, ⟨ha, _, hlo, hhi⟩, he⟩ := hp.1
  obtain ⟨⟨A, B⟩, ⟨hA, _, _, _⟩, hE⟩ := hp.2
  change halfPoint T i j.val a b = p at he
  change halfPoint T i k.val A B = p at hE
  have h : a = 0 ∧ A = 0 ∧ b = B :=
    opposite_halfPoint_eq T j.property k.property (fun h => hjk (Subtype.ext h)) ha hA
      (he.trans hE.symm)
  change cornerScale T i ≤ a + b at hlo
  change a + b ≤ 1 at hhi
  rw [← he, h.1]
  exact on_center_segment T i j.val (by linarith only [hlo, h.1]) (by linarith only [hhi, h.1])

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.kite_resplit_cover
#print axioms MelissenStatement.G4Kites.nextKite_eq_homothetic_image
#print axioms MelissenStatement.G4Kites.next_meet_side
#print axioms MelissenStatement.G4Kites.side_meet_side
