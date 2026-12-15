import Bridge
import Definitions.Euclidean
import Mathlib.Tactic.FinCases

/-!
# Four-disc interface for Hervay's Euclidean statement

`Definitions.Euclidean` is imported from the pinned Lake dependency
`bence-hervay/malfatti` at `30eb1dcb9c8e720dace16f857a967b0f4d967ed0`.
This file imports the definition of the external proposition, not its proof.
-/

namespace MelissenStatement

private theorem orderedVertices_eq (T : Triangle) :
    ![T.vertices 0, T.vertices 1, T.vertices 2] = T.vertices := by
  funext i
  fin_cases i <;> rfl

private theorem orderedVertices_independent (T : Triangle) :
    AffineIndependent ℝ ![T.vertices 0, T.vertices 1, T.vertices 2] := by
  rw [orderedVertices_eq]
  exact T.nondegenerate

/-- The fixed four-disc upper value in the pinned source; not a sequential algorithm. -/
noncomputable def hervayFourValue (T : Triangle) : ℝ :=
  let A := T.vertices 0
  let B := T.vertices 1
  let C := T.vertices 2
  let tri : Affine.Triangle ℝ Plane := ⟨![A, B, C], orderedVertices_independent T⟩
  let t := Malfatti.Statement.tanQuarter
  Real.pi * tri.inradius ^ 2 * Malfatti.Statement.greedyValue
    ![t (EuclideanGeometry.angle B A C), t (EuclideanGeometry.angle A B C),
      t (EuclideanGeometry.angle A C B)] 4

/-- Reindexing the pinned Euclidean proposition for our Triangle wrapper. -/
theorem hervay_four_upper (hu : Malfatti.Statement.EuclideanMelissen 4) :
    NonnegativeVertexUpperBound 4 hervayFourValue := by
  apply nonnegativeVertexUpperBound_of
  intro T c r hr hinside hdisj
  exact hu (T.vertices 0) (T.vertices 1) (T.vertices 2)
    (orderedVertices_independent T) c r hr hinside hdisj

/--
Conditional connection to the actual sequential conjecture. The upstream
geometric upper theorem, the equality for all actual greedy runs, and
geometric continuation must still be supplied.
-/
theorem fourTotalStrong_of_hervay_statement
    (hu : Malfatti.Statement.EuclideanMelissen 4)
    (hc : GreedyContinuesUpTo 4) (hg : GreedyValueEquals 4 hervayFourValue) :
    MelissenFourTotalStrong :=
  fourTotalStrong_of_euclideanUpper hc (hervay_four_upper hu) hg

end MelissenStatement

#print axioms MelissenStatement.fourTotalStrong_of_hervay_statement

