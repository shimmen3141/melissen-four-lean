module

public import G4FourthSame
import all Statement
import all G4CellReplacement
import all G4FourthDistinct
import all G4FourthSame
import all G4ActualShape
import all G4Comparison
import all G4ThirdStep
import all G4CornerMaximum
import all G4NextAngular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The genuine fourth choice, using the same replacement proof in the two geometric cases. -/
namespace MelissenStatement.G4Kites

open Set Finset

private def afterTwoCount (i j k : Fin 3) : ℕ :=
  (if k = i then 1 else 0) + (if k = j then 1 else 0)

/-- At each vertex choose the next angular disk after the actual two previous choices. -/
public noncomputable def fourthAngular (T : Triangle) (i j k : Fin 3) : Disc :=
  if j = i then (if k = i then thirdCornerDisk T i else cornerDisk T k)
  else distinctFourthAngular T i j k

private theorem fourthAngular_radius_formula (T : Triangle) (i j k : Fin 3) :
    (fourthAngular T i j k).radius = (initialDisk T).radius *
      G4Comparison.nextCornerRadius (cornerParameter T k) (afterTwoCount i j k) := by
  by_cases h : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [fourthAngular, thirdCornerDisk_radius, afterTwoCount,
        G4Comparison.nextCornerRadius, ← cornerParameter_sq T i, ← pow_mul]
    · simp [fourthAngular, hk, afterTwoCount, G4Comparison.nextCornerRadius, cornerParameter_sq]
      rfl
  · by_cases hi : k = i
    · subst k
      have hh : i ≠ j := fun hij => h hij.symm
      simp [fourthAngular, distinctFourthAngular, h, hh, nextCornerDisk_radius, afterTwoCount,
        G4Comparison.nextCornerRadius, ← cornerParameter_sq T i, ← pow_mul]
    · by_cases hj : k = j
      · subst k
        simp [fourthAngular, distinctFourthAngular, h, nextCornerDisk_radius, afterTwoCount,
          G4Comparison.nextCornerRadius, ← cornerParameter_sq T j, ← pow_mul]
      · simp [fourthAngular, distinctFourthAngular, h, hi, hj, afterTwoCount,
          G4Comparison.nextCornerRadius, cornerParameter_sq]
        rfl

public theorem fourthAngular_fits (T : Triangle) (i j k : Fin 3) :
    FitsAfter T (firstThree T i j) (fourthAngular T i j k) := by
  by_cases h : j = i
  · subst j
    by_cases hk : k = i
    · simpa [fourthAngular, hk] using thirdCornerDisk_fits T i
    · simpa [fourthAngular, hk] using unchangedCorner_fits_after_same (T := T) hk
  · simpa [fourthAngular, h] using distinctFourthAngular_fits T h k

private theorem angular_strictly_above_gap {T : Triangle} {d : Disc}
    (i j o : Fin 3) (n : ℕ) (hn : 1 ≤ n) (hc : n ≤ afterTwoCount i j o)
    (hub : d.radius ≤ (initialDisk T).radius * G4Comparison.sideGapBound (cornerParameter T o) n) :
    ∃ k, d.radius < (fourthAngular T i j k).radius := by
  obtain ⟨ht, hs⟩ := actual_corner_shape T
  have hcnt : (∑ k, afterTwoCount i j k) ≤ 2 := by
    classical
    simp [afterTwoCount, Finset.sum_add_distrib]
  obtain ⟨k, hk⟩ := G4Comparison.sideGap_lt_some_nextCorner (cornerParameter T) (afterTwoCount i j)
    ht hs hcnt o n hn hc
  refine ⟨k, hub.trans_lt ?_⟩
  rw [fourthAngular_radius_formula]
  exact mul_lt_mul_of_pos_left hk (initialDisk T).radius_pos

private theorem firstGap_radius_normalized (T : Triangle) (i : Fin 3) (a : Adjacent i) :
    (actualTrapezoid T i a).gapRadius =
      (initialDisk T).radius * G4Comparison.sideGapBound (cornerParameter T i) 1 := by
  simpa [G4Comparison.sideGapBound, cornerParameter] using
    actualTrapezoid_gapRadius_normalized T i a

private theorem secondGap_radius_normalized (T : Triangle) (i : Fin 3) (a : Adjacent i) :
    cornerScale T i * (actualTrapezoid T i a).gapRadius =
      (initialDisk T).radius * G4Comparison.sideGapBound (cornerParameter T i) 2 := by
  rw [firstGap_radius_normalized, ← cornerParameter_sq]
  simp [G4Comparison.sideGapBound]
  ring

private theorem firstGap_of_left {T : Triangle} {d : Disc}
    (i j : Fin 3) (a : Adjacent i) (hf : FitsAfter T (firstThree T i j) d)
    (hc : Metric.closedBall d.center d.radius ⊆ sideGapCell T i a) :
    ∃ k, d.radius < (fourthAngular T i j k).radius := by
  have hh := radius_le_actual_side_gap T i a (fits_firstTwo_of_firstThree i j hf) hc
  rw [firstGap_radius_normalized] at hh
  exact angular_strictly_above_gap i j i 1 le_rfl (by simp [afterTwoCount]) hh

private theorem firstGap_of_right {T : Triangle} {d : Disc}
    {i j : Fin 3} (h : j ≠ i) (a : Adjacent j) (hf : FitsAfter T (firstThree T i j) d)
    (hc : Metric.closedBall d.center d.radius ⊆ sideGapCell T j a) :
    ∃ k, d.radius < (fourthAngular T i j k).radius := by
  have hh := radius_le_actual_side_gap T j a (fits_otherTwo_of_distinct_firstThree h hf) hc
  rw [firstGap_radius_normalized] at hh
  exact angular_strictly_above_gap i j j 1 le_rfl (by simp [afterTwoCount, h]) hh

private theorem secondGap_of_same {T : Triangle} {d : Disc}
    (i : Fin 3) (a : Adjacent i) (hf : FitsAfter T (firstThree T i i) d)
    (hc : Metric.closedBall d.center d.radius ⊆ scaledLocalKiteCell T i (some a)) :
    ∃ k, d.radius < (fourthAngular T i i k).radius := by
  have hh := radius_le_scaled_side_gap i a hf hc
  rw [secondGap_radius_normalized] at hh
  exact angular_strictly_above_gap i i i 2 (by decide) (by simp [afterTwoCount]) hh

private theorem bound_original {T : Triangle} {d : Disc} {i j k : Fin 3}
    (hi : k ≠ i) (hj : k ≠ j)
    (hf : FitsAfter T (firstThree T i j) d)
    (hc : Metric.closedBall d.center d.radius ⊆ (actualData T).kite T k) :
    d.radius ≤ (fourthAngular T i j k).radius ∧
      (d.radius = (fourthAngular T i j k).radius → d = fourthAngular T i j k) := by
  have hI : FitsAfter T (fun _ : Fin 1 => initialDisk T) d :=
    ⟨hf.1, fun _ => by simpa [firstThree] using hf.2 (0 : Fin 3)⟩
  have hu := radius_le_corner_of_center_in_kite k hI (hc (Metric.mem_closedBall_self d.radius_pos.le))
  simpa [fourthAngular, distinctFourthAngular, hi, hj] using hu

private theorem bound_first_refinement_left {T : Triangle} {d : Disc} {i j : Fin 3}
    (h : j ≠ i) (hf : FitsAfter T (firstThree T i j) d)
    (hc : Metric.closedBall d.center d.radius ⊆ nextKite T i) :
    d.radius ≤ (fourthAngular T i j i).radius ∧
      (d.radius = (fourthAngular T i j i).radius → d = fourthAngular T i j i) := by
  simpa [fourthAngular, distinctFourthAngular, h] using
    radius_le_nextCorner_of_cell i (fits_firstTwo_of_firstThree i j hf) hc

private theorem bound_first_refinement_right {T : Triangle} {d : Disc} {i j : Fin 3}
    (h : j ≠ i) (hf : FitsAfter T (firstThree T i j) d)
    (hc : Metric.closedBall d.center d.radius ⊆ nextKite T j) :
    d.radius ≤ (fourthAngular T i j j).radius ∧
      (d.radius = (fourthAngular T i j j).radius → d = fourthAngular T i j j) := by
  simpa [fourthAngular, distinctFourthAngular, h] using
    radius_le_nextCorner_of_cell j (fits_otherTwo_of_distinct_firstThree h hf) hc

/--
Every feasible disk is bounded by an attainable angular disk with its equality
case, or is strictly smaller than at least one attainable angular disk.
-/
private theorem fourth_candidate_dichotomy {T : Triangle} {d : Disc} (i j : Fin 3)
    (hf : FitsAfter T (firstThree T i j) d) :
    (∃ k, d.radius ≤ (fourthAngular T i j k).radius ∧
      (d.radius = (fourthAngular T i j k).radius → d = fourthAngular T i j k)) ∨
    (∃ k, d.radius < (fourthAngular T i j k).radius) := by
  by_cases h : j = i
  · subst j
    obtain ⟨a, ha⟩ := fourth_after_same_one_cell i hf
    rcases a with ⟨(k | (_ | side)), hk⟩ | (_ | side)
    · exact Or.inl ⟨k.val, bound_original k.property k.property hf ha⟩
    · exact (hk rfl).elim
    · exact Or.inr (firstGap_of_left i i side hf ha)
    · exact Or.inl ⟨i, by simpa [fourthAngular] using radius_le_thirdCorner_of_scaled_cell i hf ha⟩
    · exact Or.inr (secondGap_of_same i side hf ha)
  · obtain ⟨a, ha⟩ := fourth_after_distinct_one_cell h hf
    rcases a with ⟨(k | (_ | side)), hk⟩ | (_ | side)
    · have hj : k.val ≠ j := fun hh => hk (congrArg Sum.inl (Subtype.ext hh))
      exact Or.inl ⟨k.val, bound_original k.property hj hf ha⟩
    · exact Or.inl ⟨i, bound_first_refinement_left h hf ha⟩
    · exact Or.inr (firstGap_of_left i j side hf ha)
    · exact Or.inl ⟨j, bound_first_refinement_right h hf ha⟩
    · exact Or.inr (firstGap_of_right h side hf ha)

/-- The fourth-step maximizers are exactly the largest angular candidates, with every tie. -/
public theorem fourth_step_maximal_iff (T : Triangle) (i j : Fin 3) (d : Disc) :
    IsStepMaximal T (firstThree T i j) d ↔
      ∃ k, d = fourthAngular T i j k ∧ ∀ l, (fourthAngular T i j l).radius ≤ (fourthAngular T i j k).radius := by
  constructor
  · intro h
    rcases fourth_candidate_dichotomy i j h.1 with ⟨k, hb, he⟩ | ⟨k, hk⟩
    · have heq := he (le_antisymm hb (h.2 _ (fourthAngular_fits T i j k)))
      exact ⟨k, heq, fun l => heq ▸ h.2 _ (fourthAngular_fits T i j l)⟩
    · exact (hk.not_ge (h.2 _ (fourthAngular_fits T i j k))).elim
  · rintro ⟨k, rfl, hk⟩
    refine ⟨fourthAngular_fits T i j k, fun d hd => ?_⟩
    rcases fourth_candidate_dichotomy i j hd with ⟨l, hl, _⟩ | ⟨l, hl⟩
    · exact hl.trans (hk l)
    · exact hl.le.trans (hk l)

public theorem fourth_step_exists (T : Triangle) (i j : Fin 3) :
    ∃ d, IsStepMaximal T (firstThree T i j) d := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun l => (fourthAngular T i j l).radius) Finset.univ_nonempty
  exact ⟨fourthAngular T i j k, (fourth_step_maximal_iff T i j _).2
    ⟨k, rfl, fun l => hk l (Finset.mem_univ l)⟩⟩

/-- Every actual greedy prefix of length three has the verified angular form. -/
public theorem greedy_three_prefix {T : Triangle} {prior : Fin 3 → Disc}
    (h : IsGreedy T prior) : ∃ i j, prior = firstThree T i j := by
  let prev : Fin 2 → Disc := earlier prior (2 : Fin 3)
  have hprev : IsGreedy T prev := by
    intro k
    fin_cases k
    · exact h (0 : Fin 3)
    · exact h (1 : Fin 3)
  obtain ⟨i, hi, _⟩ := greedy_two_prefix hprev
  have h0 : prior 0 = initialDisk T := congrFun hi (0 : Fin 2)
  have h1 : prior 1 = cornerDisk T i := congrFun hi (1 : Fin 2)
  have h2 := h (2 : Fin 3)
  change IsStepMaximal T prev (prior 2) at h2
  rw [hi] at h2
  obtain ⟨j, hj, _⟩ := (third_step_maximal_iff T i _).1 h2
  refine ⟨i, j, ?_⟩
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · change prior (2 : Fin 3) = firstThree T i j (2 : Fin 3)
    simpa [firstThree] using hj

/-- All fourth maximizers after every genuine greedy prefix. -/
public theorem fourth_step_after_greedy_three_iff {T : Triangle} {prior : Fin 3 → Disc}
    (h : IsGreedy T prior) (d : Disc) :
    IsStepMaximal T prior d ↔
      ∃ i j k, prior = firstThree T i j ∧ d = fourthAngular T i j k ∧
        ∀ l, (fourthAngular T i j l).radius ≤ (fourthAngular T i j k).radius := by
  constructor
  · intro hd
    obtain ⟨i, j, hp⟩ := greedy_three_prefix h
    rw [hp] at hd
    obtain ⟨k, hk, hh⟩ := (fourth_step_maximal_iff T i j d).1 hd
    exact ⟨i, j, k, hp, hk, hh⟩
  · rintro ⟨i, j, k, hp, hk, hh⟩
    rw [hp]
    exact (fourth_step_maximal_iff T i j d).2 ⟨k, hk, hh⟩

/-- No true greedy prefix shorter than four disks is a dead end. -/
public theorem greedy_continues_through_four : GreedyContinuesUpTo 4 := by
  intro T k hk prior h
  by_cases hlt : k < 3
  · exact greedy_continues_through_three T k hlt prior h
  · have he : k = 3 := by omega
    subst k
    obtain ⟨i, j, hp⟩ := greedy_three_prefix h
    rw [hp]
    exact fourth_step_exists T i j

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.fourthAngular_fits
#print axioms MelissenStatement.G4Kites.fourth_step_maximal_iff
#print axioms MelissenStatement.G4Kites.fourth_step_exists

#print axioms MelissenStatement.G4Kites.greedy_three_prefix
#print axioms MelissenStatement.G4Kites.fourth_step_after_greedy_three_iff
#print axioms MelissenStatement.G4Kites.greedy_continues_through_four
