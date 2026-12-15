module

public import Statement
import all Statement
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Residual-cell separation for the actual open/closed disks (G4 §2)

The partition hypotheses are explicit. This file does not construct the
initial corner kites or the later side trapezoids in a given triangle.
-/
namespace MelissenStatement.G4Cells

open Set

/-- An open set disjoint from a set is disjoint even from that set's closure. -/
public theorem disjoint_closure_right_of_open {X : Type*} [TopologicalSpace X]
    {u v : Set X} (hu : IsOpen u) (hd : Disjoint u v) : Disjoint u (closure v) := by
  have hv : v ⊆ uᶜ := by
    intro x hxv hxu
    exact Set.disjoint_left.mp hd hxu hxv
  have hv' := closure_minimal hv hu.isClosed_compl
  exact Set.disjoint_left.mpr fun _ hxu hxv => hv' hxv hxu

/--
The interior of a candidate disk misses the entire closed disk of a
predecessor, even when their closed boundaries touch.
-/
public theorem open_disk_disjoint_closed_of_nonoverlap {d e : Disc}
    (h : d.Nonoverlap e) :
    Disjoint (Metric.ball d.center d.radius) (Metric.closedBall e.center e.radius) := by
  rw [← closure_ball e.center e.radius_pos.ne']
  exact disjoint_closure_right_of_open Metric.isOpen_ball h

/-- The open candidate therefore misses every separator covered by predecessors. -/
public theorem open_disk_avoids_predecessors {T : Triangle} {k : ℕ} {ds : Fin k → Disc}
    {d : Disc} (h : FitsAfter T ds d) :
    Disjoint (Metric.ball d.center d.radius)
      (⋃ i, Metric.closedBall (ds i).center (ds i).radius) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hu
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hu
  exact Set.disjoint_left.mp (open_disk_disjoint_closed_of_nonoverlap
    (Disjoint.symm (h.2 i))) hx hxi

/-- A nonempty connected set covered by pairwise disjoint open cells lies in one. -/
public theorem one_open_cell {X I : Type*} [TopologicalSpace X]
    (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {s : Set X} (hne : s.Nonempty) (hpc : IsPreconnected s)
    (hcover : s ⊆ ⋃ i, U i) : ∃ i, s ⊆ U i := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover hx)
  let V := ⋃ j : {j : I // j ≠ i}, U j.val
  have hoV : IsOpen V := isOpen_iUnion fun j => ho j.val
  have hdV : Disjoint (U i) V := by
    refine Set.disjoint_left.mpr ?_
    intro y hyi hyV
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyV
    exact Set.disjoint_left.mp (hd j.property.symm) hyi hyj
  have hUV : s ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (hcover hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (Set.mem_iUnion.2 ⟨⟨j, hji⟩, hyj⟩)
  exact ⟨i, hpc.subset_left_of_subset_union (ho i) hoV hdV hUV ⟨x, hx, hxi⟩⟩

/--
Closed-cell separator principle for a prefix of an actual run.

Cells cover the closed triangle, are closed with disjoint interiors, and
their boundaries *inside* the triangular region are covered by the closed
predecessor disks. These are geometric hypotheses, not presumed proofs
about a particular decomposition. Then the entire closed candidate disk
lies in one closed cell.
-/
public theorem fitsAfter_one_closed_cell {I : Type*} {T : Triangle} {k : ℕ}
    {ds : Fin k → Disc} {d : Disc} (hf : FitsAfter T ds d)
    (C : I → Set Plane) (hclosed : ∀ i, IsClosed (C i))
    (hdisj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hcover : T.region ⊆ ⋃ i, C i)
    (hfront : ∀ i, frontier (C i) ∩ interior T.region ⊆
      ⋃ j, Metric.closedBall (ds j).center (ds j).radius) :
    ∃ i, Metric.closedBall d.center d.radius ⊆ C i := by
  have hint : Metric.ball d.center d.radius ⊆ interior T.region :=
    interior_maximal (Metric.ball_subset_closedBall.trans hf.1) Metric.isOpen_ball
  have hav : Disjoint (Metric.ball d.center d.radius)
      (⋃ j, Metric.closedBall (ds j).center (ds j).radius) := open_disk_avoids_predecessors hf
  have hcov : Metric.ball d.center d.radius ⊆ ⋃ i, interior (C i) := by
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover (interior_subset (hint hx)))
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    by_contra hni
    have hfi : x ∈ frontier (C i) := ⟨subset_closure hxi, hni⟩
    exact Set.disjoint_left.mp hav hx (hfront i ⟨hfi, hint hx⟩)
  have hne : (Metric.ball d.center d.radius).Nonempty :=
    ⟨d.center, Metric.mem_ball_self d.radius_pos⟩
  obtain ⟨i, hi⟩ := one_open_cell (fun j => interior (C j)) (fun _ => isOpen_interior)
    hdisj hne Metric.isPreconnected_ball hcov
  rw [← closure_ball d.center d.radius_pos.ne']
  exact ⟨i, closure_minimal (hi.trans interior_subset) (hclosed i)⟩

/--
Three-cell application with a single predecessor. To use it for the incircle
and its three kites, verify the stated cover, disjoint interiors and
frontier condition for those actual kites first.
-/
public theorem after_one_disk_one_of_three {T : Triangle} {prior d : Disc}
    (hf : FitsAfter T (fun _ : Fin 1 => prior) d)
    (C : Fin 3 → Set Plane) (hclosed : ∀ i, IsClosed (C i))
    (hdisj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hcover : T.region ⊆ ⋃ i, C i)
    (hfront : ∀ i, frontier (C i) ∩ interior T.region ⊆
      Metric.closedBall prior.center prior.radius) :
    ∃ i, Metric.closedBall d.center d.radius ⊆ C i :=
  fitsAfter_one_closed_cell hf C hclosed hdisj hcover
    (fun i => (hfront i).trans (Set.subset_iUnion
      (fun _ : Fin 1 => Metric.closedBall prior.center prior.radius) 0))

end MelissenStatement.G4Cells

#print axioms MelissenStatement.G4Cells.open_disk_disjoint_closed_of_nonoverlap
#print axioms MelissenStatement.G4Cells.one_open_cell
#print axioms MelissenStatement.G4Cells.fitsAfter_one_closed_cell
#print axioms MelissenStatement.G4Cells.after_one_disk_one_of_three
