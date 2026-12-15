module

public import G4KiteResplit
import all Statement
import all G4InitialKites
import all G4KiteResplit
import Mathlib.Tactic.FinCases

/-! Classification of every feasible next disk after the first corner choice. -/
namespace MelissenStatement.G4Kites

open Set

/-- The incircle followed by the indicated maximal corner disk. -/
public noncomputable def firstTwo (T : Triangle) (i : Fin 3) : Fin 2 → Disc :=
  fun j => if j = 0 then initialDisk T else cornerDisk T i

/-- An unchanged kite, the next scaled kite, or either side gap. -/
public abbrev ResidualIndex (i : Fin 3) := Adjacent i ⊕ Option (Adjacent i)

public noncomputable def residualCell (T : Triangle) (i : Fin 3) : ResidualIndex i → Set Plane
  | .inl k => (actualData T).kite T k.val
  | .inr none => nextKite T i
  | .inr (some j) => sideGapCell T i j

private theorem right_subset (T : Triangle) (i : Fin 3) (a : Option (Adjacent i)) :
    residualCell T i (.inr a) ⊆ (actualData T).kite T i := by
  cases a with
  | none => exact nextKite_subset T i
  | some j => exact sideGapCell_subset T i j

public theorem residualCell_closed (T : Triangle) (i : Fin 3) (a : ResidualIndex i) :
    IsClosed (residualCell T i a) := by
  rcases a with k | (_ | j)
  · exact (actualData T).kite_closed T k.val
  · exact nextKite_closed T i
  · exact sideGapCell_closed T i j

public theorem residualCell_cover (T : Triangle) (i : Fin 3) :
    T.region = ⋃ a : ResidualIndex i, residualCell T i a := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [(actualData T).kite_cover T] at hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    by_cases he : k = i
    · subst k
      rw [kite_resplit_cover T i] at hk
      rcases hk with hn | hs
      · exact Set.mem_iUnion.mpr ⟨.inr none, hn⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs
        exact Set.mem_iUnion.mpr ⟨.inr (some j), hj⟩
    · exact Set.mem_iUnion.mpr ⟨.inl ⟨k, he⟩, hk⟩
  · intro p hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    rw [(actualData T).kite_cover T]
    cases k with
    | inl j => exact Set.mem_iUnion.mpr ⟨j.val, hk⟩
    | inr j => exact Set.mem_iUnion.mpr ⟨i, right_subset T i j hk⟩

private theorem original_overlap_blocked (T : Triangle) {a b : Fin 3} (hab : a ≠ b) :
    (actualData T).kite T a ∩ (actualData T).kite T b ⊆
      Metric.closedBall (initialDisk T).center (initialDisk T).radius := by
  intro p hp
  have h := (actualData T).kite_meet T hab hp
  rw [actual_center] at h
  have hcontact (k : Fin 3) : point T ((actualData T).contact k) ∈
      Metric.closedBall (initialDisk T).center (initialDisk T).radius := by
    rw [Metric.mem_closedBall, actual_contact T k, dist_comm]
    exact ((asSimplex T).dist_incenter k).le
  exact G4Cells.three_spokes_covered (initialDisk T) _ hcontact h

private theorem right_overlap_blocked (T : Triangle) (i : Fin 3) {u v : Option (Adjacent i)}
    (huv : u ≠ v) :
    residualCell T i (.inr u) ∩ residualCell T i (.inr v) ⊆
      Metric.closedBall (initialDisk T).center (initialDisk T).radius ∪
      Metric.closedBall (cornerDisk T i).center (cornerDisk T i).radius := by
  intro p hp
  rcases u with (_ | j) <;> rcases v with (_ | k)
  · exact (huv rfl).elim
  · exact Or.inr (new_spoke_covered T i k.val (next_meet_side T i k hp))
  · exact Or.inr (new_spoke_covered T i j.val (next_meet_side T i j ⟨hp.2, hp.1⟩))
  · exact center_segment_covered T i (side_meet_side T i (fun h => huv (congrArg some h)) hp)

/-- Every intersection of distinct cells is blocked by at least one predecessor disk. -/
public theorem residualCell_overlap_blocked (T : Triangle) (i : Fin 3) :
    Pairwise fun u v : ResidualIndex i => residualCell T i u ∩ residualCell T i v ⊆
      ⋃ k : Fin 2, Metric.closedBall (firstTwo T i k).center (firstTwo T i k).radius := by
  have hL : Metric.closedBall (initialDisk T).center (initialDisk T).radius ⊆
      ⋃ k : Fin 2, Metric.closedBall (firstTwo T i k).center (firstTwo T i k).radius := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨0, by simpa [firstTwo] using hp⟩
  have hR : Metric.closedBall (cornerDisk T i).center (cornerDisk T i).radius ⊆
      ⋃ k : Fin 2, Metric.closedBall (firstTwo T i k).center (firstTwo T i k).radius := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨1, by simpa [firstTwo] using hp⟩
  intro u v hn p hp
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have hab : a.val ≠ b.val := fun h => hn (congrArg Sum.inl (Subtype.ext h))
      exact hL (original_overlap_blocked T hab hp)
    | inr b =>
      exact hL (original_overlap_blocked T a.property ⟨hp.1, right_subset T i b hp.2⟩)
  | inr a =>
    cases v with
    | inl b =>
      exact hL (original_overlap_blocked T b.property ⟨hp.2, right_subset T i a hp.1⟩)
    | inr b =>
      exact (union_subset hL hR)
        (right_overlap_blocked T i (fun h => hn (congrArg Sum.inr h)) hp)

/-- A feasible third disk lies as a whole closed disk in one of the five residual cells. -/
public theorem after_actual_corner_one_cell {T : Triangle} {d : Disc} (i : Fin 3)
    (hf : FitsAfter T (firstTwo T i) d) :
    ∃ a : ResidualIndex i, Metric.closedBall d.center d.radius ⊆ residualCell T i a := by
  exact fitsAfter_one_closed_cell_of_overlaps hf (residualCell T i) (residualCell_closed T i)
    (residualCell_cover T i).le (residualCell_overlap_blocked T i)

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.residualCell_cover
#print axioms MelissenStatement.G4Kites.residualCell_overlap_blocked
#print axioms MelissenStatement.G4Kites.after_actual_corner_one_cell
