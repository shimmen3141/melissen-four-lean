module

public import G4CellSeparation
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straight separator segments covered by actual closed disks

These are the two kinds of covered segments used in G4 §2: a radial spoke
and the centre segment of an externally tangent pair. The assertion that
the frontiers of specific kites/trapezoids consist of these segments is
still a separate placement/partition lemma.
-/

namespace MelissenStatement.G4Cells

open Set

/-- A radial spoke whose endpoint is in the closed disk is covered. -/
public theorem radial_segment_covered (d : Disc) {z : Plane}
    (hz : z ∈ Metric.closedBall d.center d.radius) :
    segment ℝ d.center z ⊆ Metric.closedBall d.center d.radius :=
  (convex_closedBall d.center d.radius).segment_subset
    (Metric.mem_closedBall_self d.radius_pos.le) hz

/-- In particular, the union of the three radial spokes at given contacts is covered. -/
public theorem three_spokes_covered (d : Disc) (z : Fin 3 → Plane)
    (hz : ∀ i, z i ∈ Metric.closedBall d.center d.radius) :
    (⋃ i, segment ℝ d.center (z i)) ⊆ Metric.closedBall d.center d.radius :=
  Set.iUnion_subset fun i => radial_segment_covered d (hz i)

/-- The centre segment of an externally tangent pair is covered by their closed disks. -/
public theorem tangent_centres_segment_covered (d e : Disc)
    (htan : dist d.center e.center = d.radius + e.radius) :
    segment ℝ d.center e.center ⊆
      Metric.closedBall d.center d.radius ∪ Metric.closedBall e.center e.radius := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  let z : Plane := AffineMap.lineMap d.center e.center t
  have hL : dist z d.center = t * dist d.center e.center := by
    dsimp [z]
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hR : dist z e.center = (1 - t) * dist d.center e.center := by
    dsimp [z]
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hsum : dist z d.center + dist z e.center = d.radius + e.radius := by
    rw [hL, hR, htan]
    ring
  change z ∈ Metric.closedBall d.center d.radius ∪ Metric.closedBall e.center e.radius
  by_cases hle : dist z d.center ≤ d.radius
  · exact Or.inl (Metric.mem_closedBall.mpr hle)
  · exact Or.inr (Metric.mem_closedBall.mpr (by linarith only [hsum, lt_of_not_ge hle]))

/--
Three-cell form with radial spokes as the only possible internal frontiers.
Proving that the actual corner kites meet these explicit hypotheses is
not part of this result.
-/
public theorem after_one_disk_one_of_three_spokes {T : Triangle} {prior d : Disc}
    (hf : FitsAfter T (fun _ : Fin 1 => prior) d)
    (C : Fin 3 → Set Plane) (z : Fin 3 → Plane)
    (hz : ∀ i, z i ∈ Metric.closedBall prior.center prior.radius)
    (hclosed : ∀ i, IsClosed (C i))
    (hdisj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hcover : T.region ⊆ ⋃ i, C i)
    (hfront : ∀ i, frontier (C i) ∩ interior T.region ⊆
      ⋃ j, segment ℝ prior.center (z j)) :
    ∃ i, Metric.closedBall d.center d.radius ⊆ C i :=
  after_one_disk_one_of_three hf C hclosed hdisj hcover
    (fun i => (hfront i).trans (three_spokes_covered prior z hz))

end MelissenStatement.G4Cells

#print axioms MelissenStatement.G4Cells.tangent_centres_segment_covered
#print axioms MelissenStatement.G4Cells.after_one_disk_one_of_three_spokes
