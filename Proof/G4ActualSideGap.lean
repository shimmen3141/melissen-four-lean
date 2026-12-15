module

public import G4ResidualCells
public import G4CellCoordinates
import all Statement
import all G4KiteBands
import all G4KiteResplit
import all G4ResidualCells
import all G4CornerMaximum
import all G4SideGap
import all G4CellCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Identify each actual side band with the metric trapezoid upper-bound model. -/
namespace MelissenStatement.G4Kites

open Set EuclideanGeometry G4SideGap G4Cells
open scoped RealInnerProductSpace

private noncomputable def along (T : Triangle) (i j : Fin 3) : Plane :=
  contact T j - T.vertices i

private noncomputable def up (T : Triangle) (j : Fin 3) : Plane :=
  (initialDisk T).center - contact T j

private theorem along_ne (T : Triangle) {i j : Fin 3} (h : i ≠ j) : along T i j ≠ 0 :=
  sub_ne_zero.mpr (touchpoint_ne_vertex T h)

private theorem up_norm (T : Triangle) (j : Fin 3) : ‖up T j‖ = (initialDisk T).radius := by
  rw [up, ← dist_eq_norm]
  exact (asSimplex T).dist_incenter j

private theorem up_ne (T : Triangle) (j : Fin 3) : up T j ≠ 0 := by
  intro h
  have hh := up_norm T j
  rw [h, norm_zero] at hh
  exact (initialDisk T).radius_pos.ne' hh.symm

private theorem along_up_inner_zero (T : Triangle) {i j : Fin 3} (h : i ≠ j) :
    ⟪along T i j, up T j⟫ = 0 := by
  let S := affineSpan ℝ (range ((asSimplex T).faceOpposite j).points)
  have hV : T.vertices i ∈ S := vertex_mem_adjacent_face T h
  have hQ : contact T j = (orthogonalProjection S (initialDisk T).center : Plane) := by
    unfold contact Affine.Simplex.touchpoint
    rw [(asSimplex T).excenter_empty]
    rfl
  have hQmember : contact T j ∈ S := hQ ▸ (orthogonalProjection_mem _)
  have hu : along T i j ∈ S.direction := AffineSubspace.vsub_mem_direction hQmember hV
  have hn : up T j ∈ S.directionᗮ := by
    unfold up
    rw [hQ]
    exact vsub_orthogonalProjection_mem_direction_orthogonal _ _
  exact Submodule.inner_right_of_mem_orthogonal hu hn

private noncomputable def axes (T : Triangle) (i j : Fin 3) : Fin 2 → Plane :=
  ![NormedSpace.normalize (along T i j), NormedSpace.normalize (up T j)]

private theorem axes_orthonormal (T : Triangle) {i j : Fin 3} (h : i ≠ j) :
    Orthonormal ℝ (axes T i j) := by
  have hcross : ⟪NormedSpace.normalize (along T i j), NormedSpace.normalize (up T j)⟫ = (0 : ℝ) := by
    rw [NormedSpace.normalize, NormedSpace.normalize, real_inner_smul_left, inner_smul_right,
      along_up_inner_zero T h]
    ring
  have hcross' : ⟪NormedSpace.normalize (up T j), NormedSpace.normalize (along T i j)⟫ = (0 : ℝ) := by
    rw [real_inner_comm]
    exact hcross
  constructor
  · intro k
    fin_cases k
    · exact NormedSpace.norm_normalize (along_ne T h)
    · exact NormedSpace.norm_normalize (up_ne T j)
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hcross
    · exact hcross'
    · exact (hab rfl).elim

private noncomputable def sideBasis (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    OrthonormalBasis (Fin 2) ℝ Plane :=
  OrthonormalBasis.mk (axes_orthonormal T j.property.symm)
    ((axes_orthonormal T j.property.symm).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [Plane, finrank_euclideanSpace])).ge

private theorem sideBasis_apply (T : Triangle) (i : Fin 3) (j : Adjacent i) (k : Fin 2) :
    sideBasis T i j k = axes T i j.val k := by unfold sideBasis; rw [OrthonormalBasis.coe_mk]

/-- New tangency point as origin; unit side direction and inward normal as axes. -/
public noncomputable def sideFrame (T : Triangle) (i : Fin 3) (j : Adjacent i) : Plane ≃ᵢ Plane :=
  (IsometryEquiv.vaddConst (V := Plane) (newContact T i j.val)).symm.trans
    (sideBasis T i j).repr.toIsometryEquiv

public noncomputable def sideLength (T : Triangle) (i : Fin 3) (j : Adjacent i) : ℝ :=
  ‖along T i j.val‖

private theorem sideLength_pos (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    0 < sideLength T i j := norm_pos_iff.mpr (along_ne T j.property.symm)

/-- The actual band coordinates, including the slope of the upper edge. -/
public theorem sideFrame_halfPoint (T : Triangle) (i : Fin 3) (j : Adjacent i) (a b : ℝ) :
    sidePoint (sideFrame T i j (halfPoint T i j.val a b)) =
      ⟨(a + b - cornerScale T i) * sideLength T i j, b * (initialDisk T).radius⟩ := by
  let B := sideBasis T i j
  let X := (a+b-cornerScale T i) * sideLength T i j
  let Y := b * (initialDisk T).radius
  have hd : halfPoint T i j.val a b - newContact T i j.val =
      (a+b-cornerScale T i) • along T i j.val + b • up T j.val := by
    simp only [halfPoint, newContact, AffineMap.lineMap_apply_module, along, up]
    module
  have hx : sideLength T i j • B 0 = along T i j.val := by
    change sideLength T i j • sideBasis T i j 0 = _
    rw [sideBasis_apply]
    exact NormedSpace.norm_smul_normalize _
  have hy : (initialDisk T).radius • B 1 = up T j.val := by
    change (initialDisk T).radius • sideBasis T i j 1 = _
    rw [sideBasis_apply, ← up_norm T j.val]
    exact NormedSpace.norm_smul_normalize _
  have hd' : halfPoint T i j.val a b - newContact T i j.val = X • B 0 + Y • B 1 := by
    change _ = ((a+b-cornerScale T i) * sideLength T i j) • B 0 +
      (b * (initialDisk T).radius) • B 1
    rw [mul_smul, mul_smul, hx, hy]
    exact hd
  change sidePoint (B.repr (halfPoint T i j.val a b - newContact T i j.val)) = ⟨X, Y⟩
  rw [hd', map_add, map_smul, map_smul, B.repr_self, B.repr_self]
  simp [sidePoint]

private noncomputable def gapWidth (T : Triangle) (i : Fin 3) (j : Adjacent i) : ℝ :=
  (1 - cornerScale T i) * sideLength T i j

private theorem gapWidth_pos (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    0 < gapWidth T i j :=
  mul_pos (sub_pos.mpr (cornerScale_lt_one T i)) (sideLength_pos T i j)

private theorem frame_corner (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    sidePoint (sideFrame T i j (cornerDisk T i).center) = ⟨0, (cornerDisk T i).radius⟩ := by
  have h := sideFrame_halfPoint T i j 0 (cornerScale T i)
  rw [halfPoint_axis, zero_add, sub_self, zero_mul] at h
  rw [mul_comm (cornerScale T i)] at h
  exact h

private theorem frame_initial (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    sidePoint (sideFrame T i j (initialDisk T).center) =
      ⟨gapWidth T i j, (initialDisk T).radius⟩ := by
  have h := sideFrame_halfPoint T i j 0 1
  rw [halfPoint_axis, AffineMap.lineMap_apply_one, zero_add, one_mul] at h
  exact h

private theorem width_sq (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    gapWidth T i j ^ 2 = 4 * (cornerDisk T i).radius * (initialDisk T).radius := by
  have he := sidePoint_sqDist (sideFrame T i j (initialDisk T).center)
    (sideFrame T i j (cornerDisk T i).center)
  rw [frame_initial, frame_corner, (sideFrame T i j).dist_eq, cornerDisk_dist_incircle] at he
  unfold G4SideGap.Point.sqDist at he
  dsimp only at he
  nlinarith only [he]

/-- The model trapezoid for an actual side, q from the incircle and p from the corner disk. -/
public noncomputable def actualTrapezoid (T : Triangle) (i : Fin 3) (j : Adjacent i) : Trapezoid where
  p := (cornerDisk T i).radius
  q := (initialDisk T).radius
  width := gapWidth T i j
  p_pos := (cornerDisk T i).radius_pos
  p_le_q := mul_le_of_le_one_right (initialDisk T).radius_pos.le (cornerScale_lt_one T i).le
  width_pos := gapWidth_pos T i j
  width_sq := width_sq T i j

public theorem sideGapCell_coordinates (T : Triangle) (i : Fin 3) (j : Adjacent i)
    {x : Plane} (hx : x ∈ sideGapCell T i j) :
    (actualTrapezoid T i j).Contains (sidePoint (sideFrame T i j x)) := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hlo, hhi⟩, he⟩ := hx
  change halfPoint T i j.val a b = x at he
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  let s := cornerScale T i
  let L := sideLength T i j
  let R := (initialDisk T).radius
  change s ≤ a+b at hlo
  change a+b ≤ 1 at hhi
  have hL : 0 < L := sideLength_pos T i j
  have hs : 0 < 1-s := sub_pos.mpr (cornerScale_lt_one T i)
  have hR : 0 < R := (initialDisk T).radius_pos
  rw [← he, sideFrame_halfPoint]
  change 0 ≤ (a+b-s)*L ∧ (a+b-s)*L ≤ (1-s)*L ∧ 0 ≤ b*R ∧
    ((1-s)*L) * (b*R - R*s) ≤ (R - R*s) * ((a+b-s)*L)
  refine ⟨mul_nonneg (sub_nonneg.mpr hlo) hL.le,
    mul_le_mul_of_nonneg_right (sub_le_sub_right hhi s) hL.le, mul_nonneg hb hR.le, ?_⟩
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hs.le hL.le) hR.le) ha]

/-- Apply the existing metric upper bound to a disk in either actual side cell. -/
public theorem radius_le_actual_side_gap (T : Triangle) (i : Fin 3) (j : Adjacent i) {d : Disc}
    (hf : FitsAfter T (firstTwo T i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ sideGapCell T i j) :
    d.radius ≤ (actualTrapezoid T i j).gapRadius := by
  have hl : (cornerDisk T i).Nonoverlap d := by simpa [firstTwo] using hf.2 (1 : Fin 2)
  have hr : (initialDisk T).Nonoverlap d := by simpa [firstTwo] using hf.2 (0 : Fin 2)
  exact radius_le_side_gap_of_cell (sideFrame T i j) _ d (cornerDisk T i) (initialDisk T)
    (actualTrapezoid T i j) hc (fun _ hx => sideGapCell_coordinates T i j hx)
    hl.symm hr.symm (frame_corner T i j) (frame_initial T i j) rfl rfl

/-- In units of the inradius, the side bound is the comparison's first-pair formula. -/
public theorem actualTrapezoid_gapRadius_normalized (T : Triangle) (i : Fin 3) (j : Adjacent i) :
    (actualTrapezoid T i j).gapRadius =
      (initialDisk T).radius * (Real.sqrt (cornerScale T i) / (1 + Real.sqrt (cornerScale T i)))^2 := by
  let R := (initialDisk T).radius
  let s := cornerScale T i
  let x := Real.sqrt s
  have hR : 0 < R := (initialDisk T).radius_pos
  have hs : 0 < s := cornerScale_pos T i
  have hsx : x^2 = s := Real.sq_sqrt hs.le
  have hx : 1 + x ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg s))
  change (R*s)*R / (Real.sqrt (R*s) + Real.sqrt R)^2 = R * (x/(1+x))^2
  rw [Real.sqrt_mul hR.le]
  have hd : (Real.sqrt R * x + Real.sqrt R)^2 = R * (1+x)^2 := by
    calc
      _ = (Real.sqrt R)^2 * (1+x)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hR.le]
  rw [hd, ← hsx]
  field_simp [hR.ne', hx]

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.sideFrame_halfPoint
#print axioms MelissenStatement.G4Kites.sideGapCell_coordinates
#print axioms MelissenStatement.G4Kites.radius_le_actual_side_gap

#print axioms MelissenStatement.G4Kites.actualTrapezoid_gapRadius_normalized
