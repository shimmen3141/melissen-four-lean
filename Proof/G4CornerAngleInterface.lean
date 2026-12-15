module

public import G4ActualShape
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import all G4ActualShape
import all G4Comparison

/-!
The equation exported for a legacy client of the pinned upstream definitions.
The angle theorem is already proved in G4ActualShape; no geometry is repeated.
-/
namespace MelissenStatement.G4Kites

open EuclideanGeometry

public theorem cornerParameter_eq_tan_quarter (T : Triangle) (i : Fin 3) :
    cornerParameter T i =
      Real.tan ((Real.pi - ∠ (T.vertices (i+1)) (T.vertices i) (T.vertices (i+2))) / 4) :=
  cornerParameter_eq_angle T i

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.cornerParameter_eq_tan_quarter
