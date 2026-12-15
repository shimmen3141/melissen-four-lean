module

public import G4CellSeparation
public import G4SideGap
import all Statement
import all G4SideGap
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Transport from the standard Euclidean disk to a local side trapezoid

The frame is an isometric equivalence chosen by the geometric construction.
Containment of the selected closed cell in the coordinate trapezoid and
alignment of the two predecessors are explicit hypotheses. No frame or
actual residual partition is synthesized in this file.
-/

namespace MelissenStatement.G4Cells

open G4SideGap

/-- The two coordinates of a point in EuclideanSpace, not the product metric. -/
public def sidePoint (p : Plane) : Point := ⟨p 0, p 1⟩

/-- Every pair of real coordinates arises from a point in EuclideanSpace. -/
public def planePoint (p : Point) : Plane := WithLp.toLp 2 ![p.x, p.y]

/-- The coordinate representation does not restrict possible centres or points. -/
public theorem sidePoint_planePoint (p : Point) : sidePoint (planePoint p) = p := by
  cases p
  rfl

/-- The squared distance in the local coordinate model is the Euclidean one. -/
public theorem sidePoint_sqDist (u v : Plane) :
    (sidePoint u).sqDist (sidePoint v) = dist u v ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [sidePoint, Point.sqDist, Real.dist_eq, sq_abs]

/-- Move an actual disk to the coordinates determined by the given frame. -/
public def sideDisk (f : Plane ≃ᵢ Plane) (d : Disc) : G4SideGap.Disk :=
  ⟨sidePoint (f d.center), d.radius, d.radius_pos⟩

/--
Image containment of the actual closed disk implies the entire local
closed disk lies in the trapezoid. Surjectivity is used in this direction.
-/
public theorem sideDisk_inCell (f : Plane ≃ᵢ Plane) (d : Disc) (s : Trapezoid)
    (h : ∀ p ∈ Metric.closedBall d.center d.radius, s.Contains (sidePoint (f p))) :
    (sideDisk f d).InCell s := by
  intro u hu
  let p : Plane := f.symm (planePoint u)
  have hp : f p = planePoint u := f.apply_symm_apply _
  have hsq : (sidePoint (f p)).sqDist (sidePoint (f d.center)) ≤ d.radius ^ 2 := by
    change u.sqDist (sidePoint (f d.center)) ≤ d.radius ^ 2 at hu
    simpa only [hp, sidePoint_planePoint] using hu
  rw [sidePoint_sqDist, f.isometry.dist_eq] at hsq
  have hball : p ∈ Metric.closedBall d.center d.radius :=
    Metric.mem_closedBall.mpr ((sq_le_sq₀ dist_nonneg d.radius_pos.le).mp hsq)
  simpa only [hp, sidePoint_planePoint] using h p hball

/--
Actual non-overlap of positive-radius open disks supplies the squared
centre separation used by the trapezoid bound.
-/
public theorem sideDisk_separated (f : Plane ≃ᵢ Plane)
    (d left right : Disc) (s : Trapezoid)
    (hleft : d.Nonoverlap left) (hright : d.Nonoverlap right)
    (hP : sidePoint (f left.center) = s.P) (hQ : sidePoint (f right.center) = s.Q)
    (hp : left.radius = s.p) (hq : right.radius = s.q) :
    (sideDisk f d).Separated s := by
  have hL : d.radius + left.radius ≤ dist d.center left.center :=
    (disjoint_ball_ball_iff d.radius_pos left.radius_pos).mp hleft
  have hR : d.radius + right.radius ≤ dist d.center right.center :=
    (disjoint_ball_ball_iff d.radius_pos right.radius_pos).mp hright
  constructor
  · change (s.p + d.radius) ^ 2 ≤ (sidePoint (f d.center)).sqDist s.P
    rw [← hP, sidePoint_sqDist, f.isometry.dist_eq, ← hp, add_comm left.radius d.radius]
    exact (sq_le_sq₀ (add_nonneg d.radius_pos.le left.radius_pos.le) dist_nonneg).mpr hL
  · change (s.q + d.radius) ^ 2 ≤ (sidePoint (f d.center)).sqDist s.Q
    rw [← hQ, sidePoint_sqDist, f.isometry.dist_eq, ← hq, add_comm right.radius d.radius]
    exact (sq_le_sq₀ (add_nonneg d.radius_pos.le right.radius_pos.le) dist_nonneg).mpr hR

/--
Apply the coordinate upper bound to an actual candidate already located
in a closed cell with the stated side-trapezoid coordinates.
-/
public theorem radius_le_side_gap_of_cell (f : Plane ≃ᵢ Plane) (C : Set Plane)
    (d left right : Disc) (s : Trapezoid)
    (hd : Metric.closedBall d.center d.radius ⊆ C)
    (hcell : ∀ p ∈ C, s.Contains (sidePoint (f p)))
    (hleft : d.Nonoverlap left) (hright : d.Nonoverlap right)
    (hP : sidePoint (f left.center) = s.P) (hQ : sidePoint (f right.center) = s.Q)
    (hp : left.radius = s.p) (hq : right.radius = s.q) : d.radius ≤ s.gapRadius := by
  exact G4SideGap.Disk.radius_le_gapRadius
    (sideDisk_inCell f d s (fun p hdp => hcell p (hd hdp)))
    (sideDisk_separated f d left right s hleft hright hP hQ hp hq)

end MelissenStatement.G4Cells

#print axioms MelissenStatement.G4Cells.sidePoint_sqDist
#print axioms MelissenStatement.G4Cells.sideDisk_inCell
#print axioms MelissenStatement.G4Cells.sideDisk_separated
#print axioms MelissenStatement.G4Cells.radius_le_side_gap_of_cell
