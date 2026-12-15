module

public import Statement
import all Statement
import Mathlib.Tactic.FinCases

/-!
# Connecting a fixed bound to the actual greedy conjecture

This file proves only logical/definitional bridges. Neither the geometric
upper bound (U), the identification of actual greedy values (G), nor
geometric continuation is supplied as a theorem here.
-/

namespace MelissenStatement

/-- A fixed bound is an upper bound for *all* packings in each triangle. -/
public def PackingUpperBound (n : ℕ) (value : Triangle → ℝ) : Prop :=
  ∀ (T : Triangle) (p : Fin n → Disc), IsPacking T p → totalArea p ≤ value T

/-- The completed outputs of the actual sequential procedure have this value. -/
public def GreedyValueEquals (n : ℕ) (value : Triangle → ℝ) : Prop :=
  ∀ (T : Triangle) (g : Fin n → Disc), IsGreedy T g → totalArea g = value T

/-- The vertex-set representation used in the Euclidean upper statement. -/
public theorem Triangle.region_eq_vertexHull (T : Triangle) :
    T.region = convexHull ℝ {T.vertices 0, T.vertices 1, T.vertices 2} := by
  have h : Set.range T.vertices = {T.vertices 0, T.vertices 1, T.vertices 2} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
  exact congrArg (convexHull ℝ) h

/--
Shape of the external Euclidean upper bound, repackaged to use our Triangle
record. The bound function is an explicit parameter, and zero radii are
admissible on this side. This definition does not assert an upper bound.
-/
public def NonnegativeVertexUpperBound (n : ℕ) (value : Triangle → ℝ) : Prop :=
  ∀ (T : Triangle) (c : Fin n → Plane) (r : Fin n → ℝ),
    (∀ i, 0 ≤ r i) →
    (∀ i, Metric.closedBall (c i) (r i) ⊆
      convexHull ℝ {T.vertices 0, T.vertices 1, T.vertices 2}) →
    Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) →
    (∑ i, Real.pi * r i ^ 2) ≤ value T

/-- Public introduction rule, without requiring clients to unfold the definition. -/
public theorem nonnegativeVertexUpperBound_of {n : ℕ} {value : Triangle → ℝ}
    (h : ∀ (T : Triangle) (c : Fin n → Plane) (r : Fin n → ℝ),
      (∀ i, 0 ≤ r i) →
      (∀ i, Metric.closedBall (c i) (r i) ⊆
        convexHull ℝ {T.vertices 0, T.vertices 1, T.vertices 2}) →
      Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) →
      (∑ i, Real.pi * r i ^ 2) ≤ value T) :
    NonnegativeVertexUpperBound n value := h

/-- Only the upper bound is transported; no zero disc is made positive. -/
public theorem NonnegativeVertexUpperBound.to_packing {n : ℕ} {value : Triangle → ℝ}
    (h : NonnegativeVertexUpperBound n value) : PackingUpperBound n value := by
  intro T p hp
  apply h T (fun i => (p i).center) (fun i => (p i).radius)
  · exact fun i => (p i).radius_pos.le
  · intro i
    rw [← T.region_eq_vertexHull]
    exact hp.1 i
  · exact hp.2

private def appendDisc {k : ℕ} (prior : Fin k → Disc) (d : Disc) (i : Fin (k + 1)) :
    Disc :=
  if hi : i.val < k then prior ⟨i.val, hi⟩ else d

private theorem append_at_old {k : ℕ} (prior : Fin k → Disc) (d : Disc) (i : Fin k) :
    appendDisc prior d i.castSucc = prior i :=
  dite_eq_left i.isLt

private theorem append_at_last {k : ℕ} (prior : Fin k → Disc) (d : Disc) :
    appendDisc prior d (Fin.last k) = d :=
  dite_eq_right (Nat.lt_irrefl k)

private theorem earlier_append_old {k : ℕ} (prior : Fin k → Disc) (d : Disc) (i : Fin k) :
    earlier (appendDisc prior d) i.castSucc = earlier prior i := by
  funext j
  exact dite_eq_left (Nat.lt_trans j.isLt i.isLt)

private theorem earlier_append_last {k : ℕ} (prior : Fin k → Disc) (d : Disc) :
    earlier (appendDisc prior d) (Fin.last k) = prior := by
  funext i
  exact dite_eq_left i.isLt

private theorem greedy_append {k : ℕ} {T : Triangle} {prior : Fin k → Disc} {d : Disc}
    (hp : IsGreedy T prior) (hd : IsStepMaximal T prior d) :
    IsGreedy T (appendDisc prior d) := by
  intro i
  rcases lt_or_ge i.val k with hlt | hge
  · let j : Fin k := ⟨i.val, hlt⟩
    have hj : j.castSucc = i := Fin.ext rfl
    rw [← hj, earlier_append_old, append_at_old]
    exact hp j
  · have hi : i = Fin.last k := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) hge)
    rw [hi, earlier_append_last, append_at_last]
    exact hd

/-- No-dead-end implies existence; the hypothesis still needs a geometric proof. -/
public theorem GreedyContinuesUpTo.exists {n : ℕ} (h : GreedyContinuesUpTo n) :
    GreedyExists n := by
  intro T
  have all : ∀ k : ℕ, k ≤ n → ∃ p : Fin k → Disc, IsGreedy T p := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      obtain ⟨p, hp⟩ := ih (Nat.le_of_lt hkn)
      obtain ⟨d, hd⟩ := h T k hkn p hp
      exact ⟨appendDisc p d, greedy_append hp hd⟩
  exact all n (le_refl n)

/-- With continuation and G, separate attainment of the fixed value is unnecessary. -/
public theorem attained_of_continuation_and_value {n : ℕ} {value : Triangle → ℝ}
    (hc : GreedyContinuesUpTo n) (hg : GreedyValueEquals n value) :
    ∀ T : Triangle, ∃ p : Fin n → Disc, IsPacking T p ∧ totalArea p = value T := by
  intro T
  obtain ⟨p, hp⟩ := hc.exists T
  exact ⟨p, hp.isPacking, hg T p hp⟩

/-- Conditional only: continuation, U and G give optimality on every branch. -/
public theorem totalStrong_of_bounds {n : ℕ} {value : Triangle → ℝ}
    (hc : GreedyContinuesUpTo n) (hu : PackingUpperBound n value)
    (hg : GreedyValueEquals n value) : TotalStrongMelissen n := by
  refine ⟨⟨hc.exists, ?_⟩, hc⟩
  intro T g hgreedy
  refine ⟨hgreedy.isPacking, ?_⟩
  intro p hp
  calc
    totalArea p ≤ value T := hu T p hp
    _ = totalArea g := (hg T g hgreedy).symm

/--
Connection point for four discs. One common value function must be used in
both external U and true sequential G; it cannot be chosen separately.
-/
public theorem fourTotalStrong_of_euclideanUpper {value : Triangle → ℝ}
    (hc : GreedyContinuesUpTo 4) (hu : NonnegativeVertexUpperBound 4 value)
    (hg : GreedyValueEquals 4 value) : MelissenFourTotalStrong :=
  totalStrong_of_bounds hc hu.to_packing hg

end MelissenStatement

#print axioms MelissenStatement.Triangle.region_eq_vertexHull
#print axioms MelissenStatement.NonnegativeVertexUpperBound.to_packing
#print axioms MelissenStatement.GreedyContinuesUpTo.exists
#print axioms MelissenStatement.fourTotalStrong_of_euclideanUpper
