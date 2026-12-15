module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Melissen's marble problem: statement draft only

This file specifies the actual sequential rule. It proves no optimality
claim and is independent of any contact classification or corner chains.
-/

namespace MelissenStatement

/-- The real Euclidean plane, with its Euclidean metric. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A labelled nondegenerate triangle in the plane. -/
public structure Triangle where
  vertices : Fin 3 → Plane
  nondegenerate : AffineIndependent ℝ vertices

/-- The whole closed triangular region, including its boundary. -/
public def Triangle.region (T : Triangle) : Set Plane :=
  convexHull ℝ (Set.range T.vertices)

/-- A disc of strictly positive radius. Tangency is allowed. -/
public structure Disc where
  center : Plane
  radius : ℝ
  radius_pos : 0 < radius

public def Disc.Inside (d : Disc) (T : Triangle) : Prop :=
  Metric.closedBall d.center d.radius ⊆ T.region

/-- Closed discs may touch; their open interiors cannot overlap. -/
public def Disc.Nonoverlap (d e : Disc) : Prop :=
  Disjoint (Metric.ball d.center d.radius) (Metric.ball e.center e.radius)

/-- A labelled packing of exactly `n` discs. No contact assumptions. -/
public def IsPacking {n : ℕ} (T : Triangle) (ds : Fin n → Disc) : Prop :=
  (∀ i, (ds i).Inside T) ∧ Pairwise (fun i j => (ds i).Nonoverlap (ds j))

/-- A candidate lies in the triangle and avoids the interior of every prefix disc. -/
public def FitsAfter {k : ℕ} (T : Triangle) (prior : Fin k → Disc)
    (d : Disc) : Prop :=
  d.Inside T ∧ ∀ i, (prior i).Nonoverlap d

/-- Only stages strictly earlier than `k`; the future is not used. -/
public def earlier {n : ℕ} (ds : Fin n → Disc) (k : Fin n)
    (i : Fin k.val) : Disc :=
  ds ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩

/--
A chosen disc must be feasible and at least as large as *every* disc that
fits in the residual region. A tie is allowed, not selected by a rule.
-/
public def IsStepMaximal {k : ℕ} (T : Triangle) (prior : Fin k → Disc)
    (d : Disc) : Prop :=
  FitsAfter T prior d ∧ ∀ c : Disc, FitsAfter T prior c → c.radius ≤ d.radius

/-- Every step is maximal for its actual prefix. -/
public def IsGreedy {n : ℕ} (T : Triangle) (ds : Fin n → Disc) : Prop :=
  ∀ k, IsStepMaximal T (earlier ds k) (ds k)

/-- Total area of the discs (actual units, not a sum of radii). -/
public noncomputable def totalArea {n : ℕ} (ds : Fin n → Disc) : ℝ :=
  ∑ i, Real.pi * (ds i).radius ^ 2

/-- Maximal total area among all feasible packings of the same size. -/
public def IsOptimal {n : ℕ} (T : Triangle) (ds : Fin n → Disc) : Prop :=
  IsPacking T ds ∧
    ∀ other : Fin n → Disc, IsPacking T other → totalArea other ≤ totalArea ds

/-- Existence kept separate from the optimality of every greedy output. -/
public def GreedyExists (n : ℕ) : Prop :=
  ∀ T : Triangle, ∃ ds : Fin n → Disc, IsGreedy T ds

/-- Every completed greedy run is optimal; alone this could be vacuous. -/
public def AllGreedyOutputsOptimal (n : ℕ) : Prop :=
  ∀ (T : Triangle) (ds : Fin n → Disc), IsGreedy T ds → IsOptimal T ds

/--
Separate totality obligation: every greedy prefix shorter than `n` can take
another maximal step. This excludes dead-end branches, not just vacuous
claims about completed outputs.
-/
public def GreedyContinuesUpTo (n : ℕ) : Prop :=
  ∀ (T : Triangle) (k : ℕ), k < n →
    ∀ prior : Fin k → Disc, IsGreedy T prior →
      ∃ d : Disc, IsStepMaximal T prior d

/-- Weak tie reading: there is at least one optimal greedy run in each triangle. -/
public def WeakMelissen (n : ℕ) : Prop :=
  ∀ T : Triangle, ∃ ds : Fin n → Disc, IsGreedy T ds ∧ IsOptimal T ds

/--
Strong reading about completed outputs: greedy runs exist and every completed
one is optimal. For totality of every prefix, also check `GreedyContinuesUpTo`.
-/
public def StrongMelissen (n : ℕ) : Prop :=
  GreedyExists n ∧ AllGreedyOutputsOptimal n

/-- The strong reading with an explicit no-dead-end obligation. -/
public def TotalStrongMelissen (n : ℕ) : Prop :=
  StrongMelissen n ∧ GreedyContinuesUpTo n

public def MelissenFourWeak : Prop := WeakMelissen 4
public def MelissenFourStrong : Prop := StrongMelissen 4
public def MelissenFourTotalStrong : Prop := TotalStrongMelissen 4
public def MelissenFivePlusWeak : Prop := ∀ n : ℕ, 5 ≤ n → WeakMelissen n
public def MelissenFivePlusStrong : Prop := ∀ n : ℕ, 5 ≤ n → StrongMelissen n
public def MelissenFivePlusTotalStrong : Prop := ∀ n : ℕ, 5 ≤ n → TotalStrongMelissen n

/-- Sanity check of the definitions, not an optimality or existence result. -/
public theorem IsGreedy.isPacking {n : ℕ} {T : Triangle} {ds : Fin n → Disc}
    (h : IsGreedy T ds) : IsPacking T ds := by
  constructor
  · intro i
    exact (h i).1.1
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (h j).1.2 ⟨i.val, hlt⟩
    · exact ((h i).1.2 ⟨j.val, hgt⟩).symm

/-- The strong reading entails the weak reading, not conversely by definition. -/
public theorem StrongMelissen.weak {n : ℕ} (h : StrongMelissen n) : WeakMelissen n := by
  intro T
  obtain ⟨ds, hds⟩ := h.1 T
  exact ⟨ds, hds, h.2 T ds hds⟩

end MelissenStatement

#print axioms MelissenStatement.IsGreedy.isPacking
#print axioms MelissenStatement.StrongMelissen.weak
