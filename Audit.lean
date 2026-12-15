import MelissenFour
import Statement
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace MelissenFourAudit
open Lean Elab Command MelissenStatement

private def fits {k : Nat} (T : Triangle) (earlierDiscs : Fin k → Disc) (d : Disc) : Prop :=
  Metric.closedBall d.center d.radius ⊆ convexHull ℝ (Set.range T.vertices) ∧
  ∀ i, Disjoint
    (Metric.ball (earlierDiscs i).center (earlierDiscs i).radius)
    (Metric.ball d.center d.radius)

private def maximal {k : Nat} (T : Triangle) (earlierDiscs : Fin k → Disc) (d : Disc) : Prop :=
  fits T earlierDiscs d ∧ ∀ c : Disc, fits T earlierDiscs c → c.radius ≤ d.radius

private def run {n : Nat} (T : Triangle) (ds : Fin n → Disc) : Prop :=
  ∀ k : Fin n,
    maximal T (fun i : Fin k.val => ds ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩) (ds k)

private def packing {n : Nat} (T : Triangle) (ds : Fin n → Disc) : Prop :=
  (∀ i, Metric.closedBall (ds i).center (ds i).radius ⊆ convexHull ℝ (Set.range T.vertices)) ∧
  Pairwise fun i j =>
    Disjoint (Metric.ball (ds i).center (ds i).radius) (Metric.ball (ds j).center (ds j).radius)

private noncomputable def area {n : Nat} (ds : Fin n → Disc) : ℝ :=
  ∑ i, Real.pi * (ds i).radius ^ 2

example {n : Nat} (T : Triangle) (ds : Fin n → Disc) :
    IsGreedy T ds ↔ run T ds :=
  Iff.rfl

example {n : Nat} (T : Triangle) (ds : Fin n → Disc) :
    IsPacking T ds ↔ packing T ds :=
  Iff.rfl

example (T : Triangle) :
    AffineIndependent ℝ T.vertices :=
  T.nondegenerate

example (d : Disc) : 0 < d.radius := d.radius_pos

example :
    (∀ T : Triangle, ∃ p : Fin 4 → Disc, run T p) ∧
    (∀ (T : Triangle) (p : Fin 4 → Disc), run T p →
      packing T p ∧ ∀ q : Fin 4 → Disc, packing T q → area q ≤ area p) ∧
    (∀ (T : Triangle) (k : Nat), k < 4 →
      ∀ earlierDiscs : Fin k → Disc, run T earlierDiscs →
        ∃ d : Disc, maximal T earlierDiscs d) :=
  ⟨melissen_four_totalStrong_verified.1.1, melissen_four_totalStrong_verified.1.2,
    melissen_four_totalStrong_verified.2⟩

example : Malfatti.Statement.EuclideanMelissen 4 :=
  Malfatti.Statement.euclideanMelissen_four

/-- Fail in Lean itself if a target is not a theorem, or if its transitive
dependency list includes anything outside the deliberately small allowlist. -/
private def assertAllowedAxioms (target : Name) : CommandElabM Unit := do
  match (← getEnv).find? target with
  | some (.thmInfo _) => pure ()
  | _ => throwError "{target} is not a theorem"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let dependencies ← collectAxioms target
  for dependency in dependencies do
    unless allowed.contains dependency do
      throwError "{target} uses disallowed axiom {dependency}"

run_cmd assertAllowedAxioms ``Malfatti.Statement.euclideanMelissen_four
run_cmd assertAllowedAxioms ``MelissenStatement.melissen_four_totalStrong_verified

#print axioms Malfatti.Statement.euclideanMelissen_four
#print axioms MelissenStatement.melissen_four_totalStrong_verified

end MelissenFourAudit
