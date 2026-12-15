module

public import G4ActualSideGap
import all Statement
import all G4InitialKites
import all G4CornerMaximum
import all G4KiteResplit
import all G4ResidualCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! All three angular candidates after the first corner disk, before shape comparison. -/
namespace MelissenStatement.G4Kites

open Set

/-- The dilation of a disk about a vertex, including the radius factor. -/
public noncomputable def dilateDisk (v : Plane) (s : ℝ) (hs : 0 < s) (d : Disc) : Disc :=
  ⟨AffineMap.lineMap v d.center s, s * d.radius, mul_pos hs d.radius_pos⟩

private theorem dist_dilation (v p q : Plane) (s : ℝ) (hs : 0 ≤ s) :
    dist (AffineMap.lineMap v p s) (AffineMap.lineMap v q s) = s * dist p q := by
  rw [dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  have he : ((1-s) • v + s • p) - ((1-s) • v + s • q) = s • (p-q) := by module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]

private theorem dilation_same_center (v p : Plane) (s t : ℝ) :
    AffineMap.lineMap v (AffineMap.lineMap v p t) s = AffineMap.lineMap v p (s*t) := by
  simp only [AffineMap.lineMap_apply_module]
  module

private theorem disk_ext {d e : Disc} (hc : d.center = e.center) (hr : d.radius = e.radius) :
    d = e := by
  cases d
  cases e
  congr

private theorem dilateDisk_inverse (v : Plane) (s : ℝ) (hs : 0 < s) (d : Disc) :
    dilateDisk v s hs (dilateDisk v s⁻¹ (inv_pos.mpr hs) d) = d := by
  apply disk_ext
  · change AffineMap.lineMap v (AffineMap.lineMap v d.center s⁻¹) s = d.center
    rw [dilation_same_center, mul_inv_cancel₀ hs.ne', AffineMap.lineMap_apply_one]
  · change s * (s⁻¹ * d.radius) = d.radius
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

private theorem dilation_injective (v : Plane) {s : ℝ} (hs : 0 < s) :
    Function.Injective (fun p => AffineMap.lineMap v p s) := by
  intro p q h
  have he := congrArg (fun p => AffineMap.lineMap v p s⁻¹) h
  change AffineMap.lineMap v (AffineMap.lineMap v p s) s⁻¹ =
    AffineMap.lineMap v (AffineMap.lineMap v q s) s⁻¹ at he
  rw [dilation_same_center, dilation_same_center, inv_mul_cancel₀ hs.ne',
    AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_one] at he
  exact he

private theorem closedBall_dilation_iff (v : Plane) {s : ℝ} (hs : 0 < s) (d : Disc) (x : Plane) :
    AffineMap.lineMap v x s ∈ Metric.closedBall (dilateDisk v s hs d).center (dilateDisk v s hs d).radius
      ↔ x ∈ Metric.closedBall d.center d.radius := by
  change dist (AffineMap.lineMap v x s) (AffineMap.lineMap v d.center s) ≤ s*d.radius ↔
    dist x d.center ≤ d.radius
  rw [dist_dilation _ _ _ _ hs.le, mul_le_mul_iff_right₀ hs]

private theorem closedBall_dilation_image (v : Plane) {s : ℝ} (hs : 0 < s) (d : Disc) :
    Metric.closedBall (dilateDisk v s hs d).center (dilateDisk v s hs d).radius =
      (fun p => AffineMap.lineMap v p s) '' Metric.closedBall d.center d.radius := by
  apply Subset.antisymm
  · intro x hx
    let y := AffineMap.lineMap v x s⁻¹
    have hy : AffineMap.lineMap v y s = x := by
      change AffineMap.lineMap v (AffineMap.lineMap v x s⁻¹) s = x
      rw [dilation_same_center, mul_inv_cancel₀ hs.ne', AffineMap.lineMap_apply_one]
    use y, (closedBall_dilation_iff v hs d y).1 (hy.symm ▸ hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact (closedBall_dilation_iff v hs d x).2 hx

private theorem nonoverlap_dilation_iff (v : Plane) {s : ℝ} (hs : 0 < s) (d e : Disc) :
    (dilateDisk v s hs d).Nonoverlap (dilateDisk v s hs e) ↔ d.Nonoverlap e := by
  rw [disk_nonoverlap_iff, disk_nonoverlap_iff]
  change s*d.radius + s*e.radius ≤ dist (AffineMap.lineMap v d.center s)
    (AffineMap.lineMap v e.center s) ↔ d.radius + e.radius ≤ dist d.center e.center
  rw [dist_dilation _ _ _ _ hs.le, ← mul_add, mul_le_mul_iff_right₀ hs]

private theorem dilate_initial_eq_corner (T : Triangle) (i : Fin 3) :
    dilateDisk (T.vertices i) (cornerScale T i) (cornerScale_pos T i) (initialDisk T) =
      cornerDisk T i := by
  apply disk_ext
  · rfl
  · change cornerScale T i * (initialDisk T).radius = (initialDisk T).radius * cornerScale T i
    exact mul_comm _ _

/-- The next angular disk at the same corner, after the corner disk already placed. -/
public noncomputable def nextCornerDisk (T : Triangle) (i : Fin 3) : Disc :=
  dilateDisk (T.vertices i) (cornerScale T i) (cornerScale_pos T i) (cornerDisk T i)

public theorem nextCornerDisk_radius (T : Triangle) (i : Fin 3) :
    (nextCornerDisk T i).radius = (initialDisk T).radius * cornerScale T i ^ 2 := by
  change cornerScale T i * ((initialDisk T).radius * cornerScale T i) = _
  ring

public theorem nextCornerDisk_in_nextKite (T : Triangle) (i : Fin 3) :
    Metric.closedBall (nextCornerDisk T i).center (nextCornerDisk T i).radius ⊆ nextKite T i := by
  rw [nextCornerDisk, closedBall_dilation_image, nextKite_eq_homothetic_image]
  exact Set.image_mono (cornerDisk_in_own_kite T i)

private theorem nextCornerDisk_nonoverlap_corner (T : Triangle) (i : Fin 3) :
    (cornerDisk T i).Nonoverlap (nextCornerDisk T i) := by
  rw [← dilate_initial_eq_corner T i, nextCornerDisk, nonoverlap_dilation_iff]
  exact (cornerDisk_fits T i).2 (0 : Fin 1)

private theorem nextCornerDisk_nonoverlap_initial (T : Triangle) (i : Fin 3) :
    (initialDisk T).Nonoverlap (nextCornerDisk T i) := by
  let R := (initialDisk T).radius
  let s := cornerScale T i
  let B := cornerLength T i
  have hs : 0 < s := cornerScale_pos T i
  have hR : 0 < R := (initialDisk T).radius_pos
  have h₁ : s ≤ 1 := (cornerScale_lt_one T i).le
  have hs₂ : s*s ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left h₁ hs.le, h₁]
  have hB : (1-s)*B = R+R*s := by nlinarith only [cornerScale_mul T i]
  apply (disk_nonoverlap_iff _ _).2
  rw [nextCornerDisk_radius]
  change R + R*s^2 ≤ dist (initialDisk T).center
    (AffineMap.lineMap (T.vertices i) (AffineMap.lineMap (T.vertices i) (initialDisk T).center s) s)
  rw [dilation_same_center, dist_right_lineMap, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₂)]
  change R + R*s^2 ≤ (1-s*s)*B
  calc
    R + R*s^2 ≤ (1+s)*(R+R*s) := by nlinarith only [mul_nonneg hR.le hs.le]
    _ = (1+s)*((1-s)*B) := by rw [hB]
    _ = _ := by ring

public theorem nextCornerDisk_fits (T : Triangle) (i : Fin 3) :
    FitsAfter T (firstTwo T i) (nextCornerDisk T i) := by
  refine ⟨(nextCornerDisk_in_nextKite T i).trans ((nextKite_subset T i).trans ?_), fun j => ?_⟩
  · rw [(actualData T).kite_cover T]
    exact subset_iUnion ((actualData T).kite T) i
  · by_cases hj : j = 0
    · simpa [firstTwo, hj] using nextCornerDisk_nonoverlap_initial T i
    · simpa [firstTwo, hj] using nextCornerDisk_nonoverlap_corner T i

private theorem undilate_of_nextKite {T : Triangle} (i : Fin 3) {d : Disc}
    (hf : FitsAfter T (firstTwo T i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ nextKite T i) :
    ∃ e : Disc, d = dilateDisk (T.vertices i) (cornerScale T i) (cornerScale_pos T i) e ∧
      FitsAfter T (fun _ : Fin 1 => initialDisk T) e ∧ e.center ∈ (actualData T).kite T i := by
  let s := cornerScale T i
  have hs : 0 < s := cornerScale_pos T i
  let e := dilateDisk (T.vertices i) s⁻¹ (inv_pos.mpr hs) d
  have hde : dilateDisk (T.vertices i) s hs e = d := dilateDisk_inverse _ _ hs d
  have hcell : Metric.closedBall e.center e.radius ⊆ (actualData T).kite T i := by
    intro x hx
    have hdx := (closedBall_dilation_iff (T.vertices i) hs e x).2 hx
    rw [hde] at hdx
    have h := hc hdx
    rw [nextKite_eq_homothetic_image] at h
    obtain ⟨y, hy, heq⟩ := h
    have hxy : y = x := dilation_injective (T.vertices i) hs heq
    exact hxy ▸ hy
  have hover := hf.2 (1 : Fin 2)
  have hpre : (cornerDisk T i).Nonoverlap d := by simpa [firstTwo] using hover
  rw [← dilate_initial_eq_corner T i, ← hde, nonoverlap_dilation_iff] at hpre
  refine ⟨e, hde.symm, ⟨hcell.trans ?_, fun _ => hpre⟩, hcell (Metric.mem_closedBall_self e.radius_pos.le)⟩
  rw [(actualData T).kite_cover T]
  exact subset_iUnion ((actualData T).kite T) i

/-- The scaled corner disk is the unique radius-maximizer of its own next kite. -/
public theorem radius_le_nextCorner_of_cell {T : Triangle} {d : Disc} (i : Fin 3)
    (hf : FitsAfter T (firstTwo T i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ nextKite T i) :
    d.radius ≤ (nextCornerDisk T i).radius ∧
      (d.radius = (nextCornerDisk T i).radius → d = nextCornerDisk T i) := by
  obtain ⟨e, rfl, he, hei⟩ := undilate_of_nextKite i hf hc
  have h := radius_le_corner_of_center_in_kite i he hei
  have hs := cornerScale_pos T i
  refine ⟨mul_le_mul_of_nonneg_left h.1 hs.le, fun heq => ?_⟩
  have heq' : cornerScale T i * e.radius = cornerScale T i * (cornerDisk T i).radius := heq
  have hex := h.2 (mul_left_cancel₀ hs.ne' heq')
  rw [hex]
  rfl

/-- Disks confined to distinct initial kites and avoiding the incircle cannot interfere. -/
private theorem nonoverlap_distinct_initial_kites (T : Triangle) {i j : Fin 3} (hij : i ≠ j)
    {d e : Disc} (hd : Metric.closedBall d.center d.radius ⊆ (actualData T).kite T i)
    (he : Metric.closedBall e.center e.radius ⊆ (actualData T).kite T j)
    (hI : d.Nonoverlap (initialDisk T)) : d.Nonoverlap e := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hblocked := original_overlap_blocked T hij
    ⟨hd (Metric.ball_subset_closedBall hx), he (Metric.ball_subset_closedBall hy)⟩
  exact Set.disjoint_left.mp (G4Cells.open_disk_disjoint_closed_of_nonoverlap hI) hx hblocked

/-- A maximal corner disk in either unaffected kite is still feasible after the corner placement. -/
public theorem unchangedCorner_fits (T : Triangle) {i j : Fin 3} (h : j ≠ i) :
    FitsAfter T (firstTwo T i) (cornerDisk T j) := by
  refine ⟨(cornerDisk_fits T j).1, fun k => ?_⟩
  have hI := (cornerDisk_fits T j).2 (0 : Fin 1)
  by_cases hk : k = 0
  · simpa [firstTwo, hk] using hI
  · have hh := nonoverlap_distinct_initial_kites T h
      (cornerDisk_in_own_kite T j) (cornerDisk_in_own_kite T i) hI.symm
    have hh' : (cornerDisk T i).Nonoverlap (cornerDisk T j) := hh.symm
    simpa [firstTwo, hk] using hh'

/-- The angular candidate at each vertex after the indicated first corner choice. -/
public noncomputable def thirdAngular (T : Triangle) (i k : Fin 3) : Disc :=
  if k = i then nextCornerDisk T i else cornerDisk T k

public noncomputable def thirdAngularCell (T : Triangle) (i k : Fin 3) : Set Plane :=
  if k = i then nextKite T i else (actualData T).kite T k

public theorem thirdAngular_fits (T : Triangle) (i k : Fin 3) :
    FitsAfter T (firstTwo T i) (thirdAngular T i k) := by
  by_cases hk : k = i
  · simpa [thirdAngular, hk] using nextCornerDisk_fits T i
  · simpa [thirdAngular, hk] using unchangedCorner_fits T hk

public theorem thirdAngular_in_cell (T : Triangle) (i k : Fin 3) :
    Metric.closedBall (thirdAngular T i k).center (thirdAngular T i k).radius ⊆ thirdAngularCell T i k := by
  by_cases hk : k = i
  · simpa [thirdAngular, thirdAngularCell, hk] using nextCornerDisk_in_nextKite T i
  · simpa [thirdAngular, thirdAngularCell, hk] using cornerDisk_in_own_kite T k

/-- Bound and equality characterization in every one of the three actual angular cells. -/
public theorem radius_le_thirdAngular_of_cell {T : Triangle} {d : Disc} (i k : Fin 3)
    (hf : FitsAfter T (firstTwo T i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ thirdAngularCell T i k) :
    d.radius ≤ (thirdAngular T i k).radius ∧
      (d.radius = (thirdAngular T i k).radius → d = thirdAngular T i k) := by
  by_cases hk : k = i
  · simp only [thirdAngular, thirdAngularCell, hk, ite_true] at hc ⊢
    exact radius_le_nextCorner_of_cell i hf hc
  · have hi : FitsAfter T (fun _ : Fin 1 => initialDisk T) d :=
      ⟨hf.1, fun _ => by simpa [firstTwo] using hf.2 (0 : Fin 2)⟩
    simp only [thirdAngular, thirdAngularCell, hk, ite_false] at hc ⊢
    exact radius_le_corner_of_center_in_kite k hi (hc (Metric.mem_closedBall_self d.radius_pos.le))

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.nextCornerDisk_radius
#print axioms MelissenStatement.G4Kites.nextCornerDisk_in_nextKite
#print axioms MelissenStatement.G4Kites.nextCornerDisk_fits
#print axioms MelissenStatement.G4Kites.radius_le_nextCorner_of_cell
#print axioms MelissenStatement.G4Kites.unchangedCorner_fits
#print axioms MelissenStatement.G4Kites.thirdAngular_fits
#print axioms MelissenStatement.G4Kites.thirdAngular_in_cell
#print axioms MelissenStatement.G4Kites.radius_le_thirdAngular_of_cell
