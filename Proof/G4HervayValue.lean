import G4FourValue
import G4CornerAngleInterface
import HervayAdapter

/-!
Equality with the actual value from the pinned Hervay definitions, not with a
copy of their formula. No result from Results.Four is imported here.
-/
namespace MelissenStatement.G4Kites

open EuclideanGeometry

private theorem ordered_vertices_agree (T : Triangle) :
    ![T.vertices 0, T.vertices 1, T.vertices 2] = T.vertices := by
  funext k
  fin_cases k <;> rfl

private theorem inradius_agrees (T : Triangle)
    (h : AffineIndependent ℝ ![T.vertices 0, T.vertices 1, T.vertices 2]) :
    (⟨![T.vertices 0, T.vertices 1, T.vertices 2], h⟩ : Affine.Triangle ℝ Plane).inradius =
      (initialDisk T).radius := by
  let S : Affine.Triangle ℝ Plane := ⟨![T.vertices 0, T.vertices 1, T.vertices 2], h⟩
  have hp : S.points = (asSimplex T).points := ordered_vertices_agree T
  have hs : S = asSimplex T := Affine.Simplex.ext (congrFun hp)
  change S.inradius = (asSimplex T).inradius
  rw [hs]

/-- The angle entries match the pinned function in order A, B, C. -/
public theorem cornerParameter_eq_hervay_vector (T : Triangle) :
    cornerParameter T = ![
      Malfatti.Statement.tanQuarter (∠ (T.vertices 1) (T.vertices 0) (T.vertices 2)),
      Malfatti.Statement.tanQuarter (∠ (T.vertices 0) (T.vertices 1) (T.vertices 2)),
      Malfatti.Statement.tanQuarter (∠ (T.vertices 0) (T.vertices 2) (T.vertices 1))] := by
  funext k
  rw [cornerParameter_eq_tan_quarter]
  fin_cases k
  · rfl
  · change Real.tan ((Real.pi - ∠ (T.vertices 2) (T.vertices 1) (T.vertices 0)) / 4) =
      Malfatti.Statement.tanQuarter (∠ (T.vertices 0) (T.vertices 1) (T.vertices 2))
    rw [EuclideanGeometry.angle_comm (T.vertices 2) (T.vertices 1) (T.vertices 0)]
    rfl
  · rfl

/-- The same counts, indices and fourth powers appear in the actual upstream definition. -/
public theorem normalizedChainValue_eq_hervay (T : Triangle) (m : Fin 3 → ℕ) :
    normalizedChainValue T m = Malfatti.Statement.chainValue (cornerParameter T) m := by
  rfl

/-- The supremum ranges over the identical semantically labelled allocations. -/
public theorem bestNormalizedFourChainValue_eq_hervay (T : Triangle) :
    bestNormalizedFourChainValue T = Malfatti.Statement.greedyValue (cornerParameter T) 4 := by
  unfold bestNormalizedFourChainValue Malfatti.Statement.greedyValue
  exact congrArg iSup (funext fun m : FourChainAllocation =>
    normalizedChainValue_eq_hervay T m.val)

/-- Exact equality of the two unnormalized values, for all triangles. -/
public theorem bestFourChainArea_eq_hervayFourValue (T : Triangle) :
    bestFourChainArea T = hervayFourValue T := by
  unfold bestFourChainArea hervayFourValue
  dsimp only
  rw [bestNormalizedFourChainValue_eq_hervay, inradius_agrees, ← cornerParameter_eq_hervay_vector]

/-- Hence every actual completed greedy run takes the precise pinned value. -/
public theorem actual_greedy_four_eq_hervayFourValue : GreedyValueEquals 4 hervayFourValue := by
  intro T g hg
  rw [← bestFourChainArea_eq_hervayFourValue T]
  exact actual_greedy_four_value T g hg

/-- The sole remaining premise is the external proved upper bound; it is not supplied here. -/
public theorem fourTotalStrong_of_pinned_hervay_upper
    (hU : Malfatti.Statement.EuclideanMelissen 4) : MelissenFourTotalStrong :=
  fourTotalStrong_of_hervay_statement hU greedy_continues_through_four
    actual_greedy_four_eq_hervayFourValue

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.cornerParameter_eq_hervay_vector
#print axioms MelissenStatement.G4Kites.normalizedChainValue_eq_hervay
#print axioms MelissenStatement.G4Kites.bestNormalizedFourChainValue_eq_hervay
#print axioms MelissenStatement.G4Kites.bestFourChainArea_eq_hervayFourValue
#print axioms MelissenStatement.G4Kites.actual_greedy_four_eq_hervayFourValue
#print axioms MelissenStatement.G4Kites.fourTotalStrong_of_pinned_hervay_upper
