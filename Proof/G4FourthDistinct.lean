module

public import G4CellReplacement
public import G4ThirdStep
import all Statement
import all G4NextAngular
import all G4ResidualCells
import all G4KiteResplit
import Mathlib.Tactic.FinCases

/-! The two different-angle replacements, using the same local split twice. -/
namespace MelissenStatement.G4Kites

open Set Finset

public noncomputable def firstThree (T : Triangle) (i j : Fin 3) : Fin 3 → Disc :=
  fun k => if k = 0 then initialDisk T else if k = 1 then cornerDisk T i else thirdAngular T i j

private noncomputable def oldBlocked (T : Triangle) (i : Fin 3) : Set Plane :=
  ⋃ k : Fin 2, Metric.closedBall (firstTwo T i k).center (firstTwo T i k).radius

public noncomputable def newBlocked (T : Triangle) (i j : Fin 3) : Set Plane :=
  ⋃ k : Fin 3, Metric.closedBall (firstThree T i j k).center (firstThree T i j k).radius

private theorem oldBlocked_subset_new (T : Triangle) (i j : Fin 3) :
    oldBlocked T i ⊆ newBlocked T i j := by
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  fin_cases k
  · exact Set.mem_iUnion.mpr ⟨0, by simpa [firstTwo, firstThree] using hk⟩
  · exact Set.mem_iUnion.mpr ⟨1, by simpa [firstTwo, firstThree] using hk⟩

private theorem pairBlocked_subset_new (T : Triangle) (i j : Fin 3) (h : j ≠ i) :
    oldBlocked T j ⊆ newBlocked T i j := by
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  fin_cases k
  · exact Set.mem_iUnion.mpr ⟨0, by simpa [firstTwo, firstThree] using hk⟩
  · exact Set.mem_iUnion.mpr ⟨2, by simpa [firstTwo, firstThree, thirdAngular, h] using hk⟩

public theorem fits_firstTwo_of_firstThree {T : Triangle} {d : Disc} (i j : Fin 3)
    (hf : FitsAfter T (firstThree T i j) d) : FitsAfter T (firstTwo T i) d := by
  refine ⟨hf.1, fun k => ?_⟩
  fin_cases k
  · simpa [firstTwo, firstThree] using hf.2 (0 : Fin 3)
  · simpa [firstTwo, firstThree] using hf.2 (1 : Fin 3)

public theorem fits_otherTwo_of_distinct_firstThree {T : Triangle} {d : Disc} {i j : Fin 3}
    (h : j ≠ i) (hf : FitsAfter T (firstThree T i j) d) : FitsAfter T (firstTwo T j) d := by
  refine ⟨hf.1, fun k => ?_⟩
  fin_cases k
  · simpa [firstTwo, firstThree] using hf.2 (0 : Fin 3)
  · simpa [firstTwo, firstThree, thirdAngular, h] using hf.2 (2 : Fin 3)

/-- The three children of a kite, excluding the other unaffected original kites. -/
public noncomputable def localKiteCell (T : Triangle) (i : Fin 3) (a : Option (Adjacent i)) :
    Set Plane := residualCell T i (.inr a)

public theorem localKiteCell_cover (T : Triangle) (i : Fin 3) :
    (actualData T).kite T i = ⋃ a, localKiteCell T i a := by
  rw [kite_resplit_cover]
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with hn | hs
    · exact Set.mem_iUnion.mpr ⟨none, hn⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs
      exact Set.mem_iUnion.mpr ⟨some j, hj⟩
  · intro x hx
    obtain ⟨(_ | j), h⟩ := Set.mem_iUnion.mp hx
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)

public theorem localKiteCell_subset (T : Triangle) (i : Fin 3) (a : Option (Adjacent i)) :
    localKiteCell T i a ⊆ (actualData T).kite T i := right_subset T i a

public theorem localKiteCell_closed (T : Triangle) (i : Fin 3) (a : Option (Adjacent i)) :
    IsClosed (localKiteCell T i a) := residualCell_closed T i (.inr a)

private theorem localKiteCell_overlap (T : Triangle) (i : Fin 3) :
    Pairwise fun k l => localKiteCell T i k ∩ localKiteCell T i l ⊆ oldBlocked T i :=
  fun _ _ h => residualCell_overlap_blocked T i (fun hkl => h (Sum.inr.inj hkl))

/-- Refine the unchanged kite at j, keeping all the existing cells at i. -/
public abbrev DistinctFourthIndex (i j : Fin 3) (h : j ≠ i) :=
  ReplacementIndex (Sum.inl (⟨j, h⟩ : Adjacent i) : ResidualIndex i) (Option (Adjacent j))

public noncomputable def distinctFourthCell (T : Triangle) (i j : Fin 3) (h : j ≠ i) :
    DistinctFourthIndex i j h → Set Plane :=
  replaceCell (residualCell T i) (.inl ⟨j, h⟩) (localKiteCell T j)

public theorem distinctFourthCell_cover (T : Triangle) (i j : Fin 3) (h : j ≠ i) :
    T.region = ⋃ a : DistinctFourthIndex i j h, distinctFourthCell T i j h a :=
  (residualCell_cover T i).trans
    (replaceCell_cover (residualCell T i) (.inl ⟨j, h⟩) (localKiteCell T j) (localKiteCell_cover T j))

public theorem distinctFourthCell_closed (T : Triangle) (i j : Fin 3) (h : j ≠ i)
    (a : DistinctFourthIndex i j h) : IsClosed (distinctFourthCell T i j h a) :=
  replaceCell_closed _ _ _ (residualCell_closed T i) (localKiteCell_closed T j) a

public theorem distinctFourthCell_overlap (T : Triangle) (i j : Fin 3) (h : j ≠ i) :
    Pairwise fun u v : DistinctFourthIndex i j h =>
      distinctFourthCell T i j h u ∩ distinctFourthCell T i j h v ⊆ newBlocked T i j :=
  replaceCell_overlap _ _ _ (oldBlocked_subset_new T i j) (localKiteCell_subset T j)
    (residualCell_overlap_blocked T i)
    (fun _ _ hkl => (localKiteCell_overlap T j hkl).trans (pairBlocked_subset_new T i j h))

/-- After angular disks in two distinct corners, every feasible fourth closed disk is in one cell. -/
public theorem fourth_after_distinct_one_cell {T : Triangle} {d : Disc} {i j : Fin 3} (h : j ≠ i)
    (hf : FitsAfter T (firstThree T i j) d) :
    ∃ a : DistinctFourthIndex i j h,
      Metric.closedBall d.center d.radius ⊆ distinctFourthCell T i j h a :=
  fitsAfter_one_closed_cell_of_overlaps hf (distinctFourthCell T i j h)
    (distinctFourthCell_closed T i j h) (distinctFourthCell_cover T i j h).le
    (distinctFourthCell_overlap T i j h)

/-- Adding a predecessor in a different original kite causes no new interior overlap. -/
private theorem fits_distinct_two_corner_disks (T : Triangle) {i j : Fin 3}
    (h : j ≠ i) {d : Disc}
    (hi : FitsAfter T (firstTwo T i) d) (hj : FitsAfter T (firstTwo T j) d) :
    FitsAfter T (firstThree T i j) d := by
  refine ⟨hi.1, fun l => ?_⟩
  fin_cases l
  · simpa [firstTwo, firstThree] using hi.2 (0 : Fin 2)
  · simpa [firstTwo, firstThree] using hi.2 (1 : Fin 2)
  · simpa [firstTwo, firstThree, thirdAngular, h] using hj.2 (1 : Fin 2)

/-- Fourth angular candidates in the distinct-corners case. -/
public noncomputable def distinctFourthAngular (T : Triangle) (i j k : Fin 3) : Disc :=
  if k = i ∨ k = j then nextCornerDisk T k else cornerDisk T k

public theorem distinctFourthAngular_fits (T : Triangle) {i j : Fin 3} (h : j ≠ i) (k : Fin 3) :
    FitsAfter T (firstThree T i j) (distinctFourthAngular T i j k) := by
  have oldCell (l : Fin 3) := (nextCornerDisk_in_nextKite T l).trans (nextKite_subset T l)
  have addOther {l m : Fin 3} (hm : l ≠ m) : FitsAfter T (firstTwo T m) (nextCornerDisk T l) := by
    have hf := nextCornerDisk_fits T l
    have hi : (initialDisk T).Nonoverlap (nextCornerDisk T l) := by
      simpa [firstTwo] using hf.2 (0 : Fin 2)
    have hc : (nextCornerDisk T l).Nonoverlap (cornerDisk T m) :=
      nonoverlap_distinct_initial_kites T hm (oldCell l) (cornerDisk_in_own_kite T m) hi.symm
    refine ⟨hf.1, fun n => ?_⟩
    fin_cases n
    · exact hi
    · have hx : (cornerDisk T m).Nonoverlap (nextCornerDisk T l) := hc.symm
      exact hx
  by_cases hi : k = i
  · subst k
    simpa [distinctFourthAngular] using
      fits_distinct_two_corner_disks T h (nextCornerDisk_fits T i) (addOther h.symm)
  · by_cases hj : k = j
    · subst k
      simpa [distinctFourthAngular] using
        fits_distinct_two_corner_disks T h (addOther h) (nextCornerDisk_fits T j)
    · simpa [distinctFourthAngular, hi, hj] using
        fits_distinct_two_corner_disks T h
          (unchangedCorner_fits T hi) (unchangedCorner_fits T hj)

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.localKiteCell_cover
#print axioms MelissenStatement.G4Kites.distinctFourthCell_cover
#print axioms MelissenStatement.G4Kites.distinctFourthCell_overlap
#print axioms MelissenStatement.G4Kites.fourth_after_distinct_one_cell
#print axioms MelissenStatement.G4Kites.distinctFourthAngular_fits
