module

public import G4ActualShape
import all Statement
import all G4NextAngular
import all G4ActualShape
import all G4ResidualCells
import all G4CornerMaximum
import all G4Comparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The full third greedy choice, including every tie among angular candidates. -/
namespace MelissenStatement.G4Kites

open Set Finset

private def afterOneCount (i k : Fin 3) : ℕ := if k = i then 1 else 0

private theorem thirdAngular_radius_formula (T : Triangle) (i k : Fin 3) :
    (thirdAngular T i k).radius = (initialDisk T).radius *
      G4Comparison.nextCornerRadius (cornerParameter T k) (afterOneCount i k) := by
  by_cases hk : k = i
  · subst k
    simp [thirdAngular, nextCornerDisk_radius, afterOneCount, G4Comparison.nextCornerRadius,
      cornerParameter_sq]
  · simp only [thirdAngular, ite_eq_right hk, afterOneCount, G4Comparison.nextCornerRadius,
      Nat.zero_add, pow_one, cornerParameter_sq]
    rfl

/-- An actual side-cell disk is strictly smaller than at least one feasible angular disk. -/
public theorem actual_side_lt_some_thirdAngular {T : Triangle} {d : Disc} (i : Fin 3)
    (j : Adjacent i) (hf : FitsAfter T (firstTwo T i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ sideGapCell T i j) :
    ∃ k, d.radius < (thirdAngular T i k).radius := by
  obtain ⟨ht, hs⟩ := actual_corner_shape T
  have hn : (∑ k, afterOneCount i k) ≤ 2 := by simp [afterOneCount]
  obtain ⟨k, hk⟩ := G4Comparison.sideGap_lt_some_nextCorner (cornerParameter T) (afterOneCount i)
    ht hs hn i 1 le_rfl (by simp [afterOneCount])
  refine ⟨k, (radius_le_actual_side_gap T i j hf hc).trans_lt ?_⟩
  rw [actualTrapezoid_gapRadius_normalized, thirdAngular_radius_formula]
  apply mul_lt_mul_of_pos_left _ (initialDisk T).radius_pos
  simpa [G4Comparison.sideGapBound, cornerParameter] using hk

private theorem residual_angular_or_strictly_smaller {T : Triangle} {d : Disc} (i : Fin 3)
    (hf : FitsAfter T (firstTwo T i) d) :
    (∃ k, Metric.closedBall d.center d.radius ⊆ thirdAngularCell T i k) ∨
      (∃ k, d.radius < (thirdAngular T i k).radius) := by
  obtain ⟨a, ha⟩ := after_actual_corner_one_cell i hf
  rcases a with k | (_ | j)
  · exact Or.inl ⟨k.val, by simpa [thirdAngularCell, residualCell, k.property] using ha⟩
  · exact Or.inl ⟨i, by simpa [thirdAngularCell, residualCell] using ha⟩
  · exact Or.inr (actual_side_lt_some_thirdAngular i j hf ha)

/-- For each second-step branch, all and only the largest angular candidates are next. -/
public theorem third_step_maximal_iff (T : Triangle) (i : Fin 3) (d : Disc) :
    IsStepMaximal T (firstTwo T i) d ↔
      ∃ k, d = thirdAngular T i k ∧ ∀ j, (thirdAngular T i j).radius ≤ (thirdAngular T i k).radius := by
  constructor
  · intro h
    rcases residual_angular_or_strictly_smaller i h.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hu := radius_le_thirdAngular_of_cell i k h.1 hk
      have hD := hu.2 (le_antisymm hu.1 (h.2 _ (thirdAngular_fits T i k)))
      exact ⟨k, hD, fun j => hD ▸ h.2 _ (thirdAngular_fits T i j)⟩
    · exact (hk.not_ge (h.2 _ (thirdAngular_fits T i k))).elim
  · rintro ⟨k, rfl, hk⟩
    refine ⟨thirdAngular_fits T i k, fun c hc => ?_⟩
    rcases residual_angular_or_strictly_smaller i hc with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (radius_le_thirdAngular_of_cell i j hc hj).1.trans (hk j)
    · exact hj.le.trans (hk j)

public theorem third_step_exists (T : Triangle) (i : Fin 3) :
    ∃ d, IsStepMaximal T (firstTwo T i) d := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => (thirdAngular T i j).radius) Finset.univ_nonempty
  exact ⟨thirdAngular T i k, (third_step_maximal_iff T i _).2
    ⟨k, rfl, fun j => hk j (Finset.mem_univ j)⟩⟩

/-- An arbitrary true greedy prefix of length two has the incircle and a maximum original corner. -/
public theorem greedy_two_prefix {T : Triangle} {prior : Fin 2 → Disc}
    (h : IsGreedy T prior) :
    ∃ i, prior = firstTwo T i ∧ ∀ j, (cornerDisk T j).radius ≤ (cornerDisk T i).radius := by
  have h0 : prior 0 = initialDisk T := (first_step_maximal_iff T _ _).1 (h (0 : Fin 2))
  have hprev : earlier prior (1 : Fin 2) = fun _ : Fin 1 => initialDisk T := by
    funext j
    fin_cases j
    exact h0
  have h1 := h (1 : Fin 2)
  change IsStepMaximal T (earlier prior (1 : Fin 2)) (prior 1) at h1
  rw [hprev] at h1
  obtain ⟨i, hi, hm⟩ := (second_step_maximal_iff T _).1 h1
  refine ⟨i, ?_, hm⟩
  funext k
  fin_cases k
  · exact h0
  · exact hi

/-- The third-step characterization is stated for every genuine greedy prefix, not a fixed choice. -/
public theorem third_step_after_greedy_two_iff {T : Triangle} {prior : Fin 2 → Disc}
    (h : IsGreedy T prior) (d : Disc) :
    IsStepMaximal T prior d ↔
      ∃ i k, prior = firstTwo T i ∧ d = thirdAngular T i k ∧
        ∀ j, (thirdAngular T i j).radius ≤ (thirdAngular T i k).radius := by
  constructor
  · intro hd
    obtain ⟨i, hi, _⟩ := greedy_two_prefix h
    rw [hi] at hd
    obtain ⟨k, hk, hh⟩ := (third_step_maximal_iff T i d).1 hd
    exact ⟨i, k, hi, hk, hh⟩
  · rintro ⟨i, k, hi, hk, hh⟩
    rw [hi]
    exact (third_step_maximal_iff T i d).2 ⟨k, hk, hh⟩

/-- No true greedy prefix shorter than three disks is a dead end. -/
public theorem greedy_continues_through_three : GreedyContinuesUpTo 3 := by
  intro T k hk prior h
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases casesK with rfl | rfl | rfl
  · exact ⟨initialDisk T, (first_step_maximal_iff T prior _).2 rfl⟩
  · have h0 : prior 0 = initialDisk T := (first_step_maximal_iff T _ _).1 (h (0 : Fin 1))
    have hp : prior = fun _ : Fin 1 => initialDisk T := by
      funext j
      fin_cases j
      exact h0
    rw [hp]
    exact second_step_exists T
  · obtain ⟨i, hi, _⟩ := greedy_two_prefix h
    rw [hi]
    exact third_step_exists T i

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.actual_side_lt_some_thirdAngular
#print axioms MelissenStatement.G4Kites.third_step_maximal_iff
#print axioms MelissenStatement.G4Kites.third_step_exists
#print axioms MelissenStatement.G4Kites.greedy_two_prefix
#print axioms MelissenStatement.G4Kites.third_step_after_greedy_two_iff

#print axioms MelissenStatement.G4Kites.greedy_continues_through_three
