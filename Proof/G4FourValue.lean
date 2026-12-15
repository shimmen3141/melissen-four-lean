module

public import G4FiniteChoice
import all Statement
import all Bridge
import all G4FiniteChoice
import all G4FourthStep
import all G4ThirdStep
import all G4CornerMaximum
import all G4ResidualCells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Identify the actual four-step greedy output with the best three labelled chain terms. -/
namespace MelissenStatement.G4Kites

open Finset Set

public abbrev FourChainAllocation := {m : Fin 3 → ℕ // (∑ i, m i) + 1 = 4}

/-- In units of π times the square of the inradius. -/
public noncomputable def bestNormalizedFourChainValue (T : Triangle) : ℝ :=
  ⨆ m : FourChainAllocation, normalizedChainValue T m.val

public noncomputable def bestFourChainArea (T : Triangle) : ℝ :=
  Real.pi * (initialDisk T).radius^2 * bestNormalizedFourChainValue T

private theorem count_sum_increment (m : Fin 3 → ℕ) (k : Fin 3) :
    (∑ l, incrementCorner m k l) = (∑ l, m l) + 1 := by
  classical
  simp [incrementCorner, Finset.sum_add_distrib]

private theorem count_le_total (m : Fin 3 → ℕ) (k : Fin 3) :
    m k ≤ ∑ l, m l :=
  single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

private theorem allocation_count (m : FourChainAllocation) : (∑ i, m.val i) = 3 := by
  have := m.property
  omega

private theorem allocation_each_le (m : FourChainAllocation) (i : Fin 3) : m.val i ≤ 3 :=
  (count_le_total m.val i).trans_eq (allocation_count m)

private theorem top_allocation_has_best_value (T : Triangle) (a : FourChainAllocation)
    (ha : HasLargest (angularWeight T) (chainPrefix a.val)) :
    normalizedChainValue T a.val = bestNormalizedFourChainValue T := by
  have hle (b : FourChainAllocation) : normalizedChainValue T b.val ≤ normalizedChainValue T a.val := by
    rw [normalizedChainValue_eq_prefix T b.val (allocation_each_le b),
      normalizedChainValue_eq_prefix T a.val (allocation_each_le a)]
    have hc : (chainPrefix b.val).card = (chainPrefix a.val).card := by
      rw [chainPrefix_card _ (allocation_each_le b), chainPrefix_card _ (allocation_each_le a),
        allocation_count b, allocation_count a]
    linarith only [sum_le_of_largest ha hc]
  let _ : Nonempty FourChainAllocation := ⟨a⟩
  unfold bestNormalizedFourChainValue
  have hbdd : BddAbove (Set.range fun b : FourChainAllocation => normalizedChainValue T b.val) :=
    ⟨normalizedChainValue T a.val, fun _ h => by
      obtain ⟨b, hb⟩ := h
      rw [← hb]
      exact hle b⟩
  exact le_antisymm (le_ciSup hbdd a) (ciSup_le hle)

private theorem cornerDisk_radius_formula (T : Triangle) (i : Fin 3) :
    (cornerDisk T i).radius =
      (initialDisk T).radius * G4Comparison.nextCornerRadius (cornerParameter T i) 0 := by
  simp [G4Comparison.nextCornerRadius, cornerParameter_sq]
  rfl

private theorem normalized_compare (T : Triangle) {x y : ℝ}
    (h : (initialDisk T).radius*x ≤ (initialDisk T).radius*y) : x ≤ y :=
  (mul_le_mul_iff_right₀ (initialDisk T).radius_pos).mp h

/-- Every true completed run has a top-three certificate on the nine distinct chain labels. -/
public theorem actual_greedy_four_top_labels (T : Triangle) (g : Fin 4 → Disc) (hg : IsGreedy T g) :
    ∃ a : FourChainAllocation, (chainPrefix a.val).card = 3 ∧
      HasLargest (angularWeight T) (chainPrefix a.val) ∧
      totalArea g = Real.pi * (initialDisk T).radius^2 * normalizedChainValue T a.val := by
  let prev : Fin 3 → Disc := earlier g (3 : Fin 4)
  have hprev : IsGreedy T prev := by
    intro l
    fin_cases l
    · exact hg (0 : Fin 4)
    · exact hg (1 : Fin 4)
    · exact hg (2 : Fin 4)
  obtain ⟨i, j, hp⟩ := greedy_three_prefix hprev
  have h0 : g 0 = initialDisk T := congrFun hp (0 : Fin 3)
  have h1 : g 1 = cornerDisk T i := congrFun hp (1 : Fin 3)
  have h2 : g 2 = thirdAngular T i j := congrFun hp (2 : Fin 3)
  have h3step := hg (3 : Fin 4)
  change IsStepMaximal T prev (g 3) at h3step
  rw [hp] at h3step
  obtain ⟨k, h3, hb3⟩ := (fourth_step_maximal_iff T i j _).1 h3step
  have hfirst : earlier g (1 : Fin 4) = fun _ : Fin 1 => initialDisk T := by
    funext l
    fin_cases l
    exact h0
  have hsecond : earlier g (2 : Fin 4) = firstTwo T i := by
    funext l
    fin_cases l
    · exact h0
    · exact h1
  have h1step := hg (1 : Fin 4)
  have h2step := hg (2 : Fin 4)
  change IsStepMaximal T (earlier g (1 : Fin 4)) (g 1) at h1step
  change IsStepMaximal T (earlier g (2 : Fin 4)) (g 2) at h2step
  rw [hfirst] at h1step
  rw [hsecond] at h2step
  have hb1 (l : Fin 3) : (cornerDisk T l).radius ≤ (cornerDisk T i).radius := by
    rw [← h1]
    exact h1step.2 _ (cornerDisk_fits T l)
  have hb2 (l : Fin 3) : (thirdAngular T i l).radius ≤ (thirdAngular T i j).radius := by
    rw [← h2]
    exact h2step.2 _ (thirdAngular_fits T i l)

  let m0 : Fin 3 → ℕ := fun _ => 0
  let m1 := incrementCorner m0 i
  let m2 := incrementCorner m1 j
  let m3 := incrementCorner m2 k
  have hm0 : (∑ l, m0 l) = 0 := by simp [m0]
  have hm1 : (∑ l, m1 l) = 1 := by rw [count_sum_increment, hm0]
  have hm2 : (∑ l, m2 l) = 2 := by rw [count_sum_increment, hm1]
  have hm3 : (∑ l, m3 l) = 3 := by rw [count_sum_increment, hm2]
  have hf0 (l : Fin 3) : m0 l < 3 := by decide
  have hf1 (l : Fin 3) : m1 l < 3 := (count_le_total m1 l).trans_lt (by rw [hm1]; decide)
  have hf2 (l : Fin 3) : m2 l < 3 := (count_le_total m2 l).trans_lt (by rw [hm2]; decide)
  have hM1 : m1 = afterOneCount i := by funext l; simp [m1, m0, incrementCorner, afterOneCount]
  have hM2 : m2 = afterTwoCount i j := by funext l; simp [m2, hM1, incrementCorner, afterOneCount, afterTwoCount]
  have hr1 (l : Fin 3) : (cornerDisk T l).radius =
      (initialDisk T).radius * G4Comparison.nextCornerRadius (cornerParameter T l) (m0 l) :=
    cornerDisk_radius_formula T l
  have hr2 (l : Fin 3) : (thirdAngular T i l).radius =
      (initialDisk T).radius * G4Comparison.nextCornerRadius (cornerParameter T l) (m1 l) := by
    rw [hM1]
    exact thirdAngular_radius_formula T i l
  have hr3 (l : Fin 3) : (fourthAngular T i j l).radius =
      (initialDisk T).radius * G4Comparison.nextCornerRadius (cornerParameter T l) (m2 l) := by
    rw [hM2]
    exact fourthAngular_radius_formula T i j l
  have hE : chainPrefix m0 = ∅ := by ext a; simp [chainPrefix, m0]
  have ht0 : HasLargest (angularWeight T) (chainPrefix m0) := hE ▸ largest_empty _
  have ht1 : HasLargest (angularWeight T) (chainPrefix m1) :=
    largest_prefix_increment T m0 i hf0 ht0 fun l =>
      normalized_compare T (by simpa only [hr1] using hb1 l)
  have ht2 : HasLargest (angularWeight T) (chainPrefix m2) :=
    largest_prefix_increment T m1 j hf1 ht1 fun l =>
      normalized_compare T (by simpa only [hr2] using hb2 l)
  have ht3 : HasLargest (angularWeight T) (chainPrefix m3) :=
    largest_prefix_increment T m2 k hf2 ht2 fun l =>
      normalized_compare T (by simpa only [hr3] using hb3 l)
  let a : FourChainAllocation := ⟨m3, by rw [hm3]⟩

  have hA : ∑ b ∈ chainPrefix m3, angularWeight T b =
      angularWeight T (cornerHead m0 i (hf0 i)) +
      angularWeight T (cornerHead m1 j (hf1 j)) +
      angularWeight T (cornerHead m2 k (hf2 k)) := by
    rw [show chainPrefix m3 = insert (cornerHead m2 k (hf2 k)) (chainPrefix m2) from
      chainPrefix_increment m2 k (hf2 k), Finset.sum_insert (cornerHead_fresh m2 k (hf2 k))]
    rw [show chainPrefix m2 = insert (cornerHead m1 j (hf1 j)) (chainPrefix m1) from
      chainPrefix_increment m1 j (hf1 j), Finset.sum_insert (cornerHead_fresh m1 j (hf1 j))]
    rw [show chainPrefix m1 = insert (cornerHead m0 i (hf0 i)) (chainPrefix m0) from
      chainPrefix_increment m0 i (hf0 i), Finset.sum_insert (cornerHead_fresh m0 i (hf0 i)), hE,
      Finset.sum_empty]
    ring
  have hS1 : (g 1).radius^2 =
      (initialDisk T).radius^2 * angularWeight T (cornerHead m0 i (hf0 i)) := by
    rw [h1, hr1, mul_pow, head_weight_sq T m0 i (hf0 i)]
  have hS2 : (g 2).radius^2 =
      (initialDisk T).radius^2 * angularWeight T (cornerHead m1 j (hf1 j)) := by
    rw [h2, hr2, mul_pow, head_weight_sq T m1 j (hf1 j)]
  have hS3 : (g 3).radius^2 =
      (initialDisk T).radius^2 * angularWeight T (cornerHead m2 k (hf2 k)) := by
    rw [h3, hr3, mul_pow, head_weight_sq T m2 k (hf2 k)]
  have hCard : (chainPrefix a.val).card = 3 := by
    rw [chainPrefix_card _ (allocation_each_le a), allocation_count a]
  refine ⟨a, hCard, ht3, ?_⟩
  rw [totalArea, Fin.sum_univ_four, h0, hS1, hS2, hS3,
    normalizedChainValue_eq_prefix T a.val (allocation_each_le a)]
  change _ = Real.pi * (initialDisk T).radius^2 * (1 + ∑ b ∈ chainPrefix m3, angularWeight T b)
  rw [hA]
  ring

/-- The exact value of every completed actual greedy run, not just one successful tie order. -/
public theorem actual_greedy_four_value : GreedyValueEquals 4 bestFourChainArea := by
  intro T g hg
  obtain ⟨a, _, ha, harea⟩ := actual_greedy_four_top_labels T g hg
  change totalArea g = Real.pi * (initialDisk T).radius^2 * bestNormalizedFourChainValue T
  rw [harea, top_allocation_has_best_value T a ha]

/-- The geometric continuation theorem supplies a nonvacuous exact-valued packing. -/
public theorem bestFourChainArea_attained (T : Triangle) :
    ∃ p : Fin 4 → Disc, IsPacking T p ∧ totalArea p = bestFourChainArea T :=
  attained_of_continuation_and_value greedy_continues_through_four actual_greedy_four_value T

/-- Only the global upper bound for the same value is now a further hypothesis. -/
public theorem fourTotalStrong_of_bestChainUpper
    (hU : NonnegativeVertexUpperBound 4 bestFourChainArea) : MelissenFourTotalStrong :=
  fourTotalStrong_of_euclideanUpper greedy_continues_through_four hU actual_greedy_four_value

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.actual_greedy_four_top_labels
#print axioms MelissenStatement.G4Kites.actual_greedy_four_value
#print axioms MelissenStatement.G4Kites.bestFourChainArea_attained
#print axioms MelissenStatement.G4Kites.fourTotalStrong_of_bestChainUpper
