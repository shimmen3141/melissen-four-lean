module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-disc comparison for normalized corner and side-gap radii

Only the real inequalities are proved here. The side-gap formula must already
be a geometric upper bound for the region being considered, and the next
corner radii must be attainable. No classification of residual cells or
global optimality assertion is built into these definitions.
-/

namespace MelissenStatement.G4Comparison

/-- The three positive quarter-complement tangents satisfy this identity. -/
public def ShapeIdentity (t : Fin 3 → ℝ) : Prop :=
  t 0 * t 1 + t 1 * t 2 + t 2 * t 0 = 1

public noncomputable def angleParameter (a : ℝ) : ℝ :=
  Real.tan ((Real.pi - a) / 4)

private theorem tan_shape_of_sum {u v w : ℝ}
    (hs : u + v + w = Real.pi / 2)
    (hu : Real.cos u ≠ 0) (hv : Real.cos v ≠ 0) (hw : Real.cos w ≠ 0) :
    Real.tan u * Real.tan v + Real.tan v * Real.tan w + Real.tan w * Real.tan u = 1 := by
  have hcos : Real.cos (u + v + w) = 0 := by rw [hs, Real.cos_pi_div_two]
  rw [Real.cos_add, Real.cos_add, Real.sin_add] at hcos
  simp only [Real.tan_eq_sin_div_cos]
  field_simp [hu, hv, hw]
  nlinarith only [hcos]

/-- For positive angles summing to pi, derive both hypotheses used below. -/
public theorem shape_of_positive_angles (a : Fin 3 → ℝ)
    (hpos : ∀ i, 0 < a i) (hs : a 0 + a 1 + a 2 = Real.pi) :
    (∀ i, 0 < angleParameter (a i) ∧ angleParameter (a i) < 1) ∧
      ShapeIdentity (fun i => angleParameter (a i)) := by
  have hlt (i : Fin 3) : a i < Real.pi := by
    fin_cases i
    · change a 0 < Real.pi
      linarith only [hs, hpos 1, hpos 2]
    · change a 1 < Real.pi
      linarith only [hs, hpos 0, hpos 2]
    · change a 2 < Real.pi
      linarith only [hs, hpos 0, hpos 1]
  have hquarter (i : Fin 3) :
      0 < (Real.pi - a i) / 4 ∧ (Real.pi - a i) / 4 < Real.pi / 4 :=
    ⟨by linarith only [hlt i], by linarith only [hpos i]⟩
  have hcos (i : Fin 3) : Real.cos ((Real.pi - a i) / 4) ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo ?_).ne'
    exact ⟨by linarith only [(hquarter i).1, Real.pi_pos],
      by linarith only [(hquarter i).2, Real.pi_pos]⟩
  constructor
  · intro i
    unfold angleParameter
    have hfour : Real.pi / 4 < Real.pi / 2 := by linarith only [Real.pi_pos]
    refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (hquarter i).1
      ((hquarter i).2.trans hfour), ?_⟩
    calc
      _ < Real.tan (Real.pi / 4) :=
        Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (hquarter i).1.le hfour (hquarter i).2
      _ = 1 := Real.tan_pi_div_four
  · unfold ShapeIdentity angleParameter
    refine tan_shape_of_sum ?_ (hcos 0) (hcos 1) (hcos 2)
    linarith only [hs]

/-- The next corner-chain radius after `m` discs in that corner, with inradius 1. -/
public def nextCornerRadius (t : ℝ) (m : ℕ) : ℝ :=
  (t ^ (m + 1)) ^ 2

/-- The normalized side-gap upper bound for the `j`-th consecutive pair. -/
public noncomputable def sideGapBound (t : ℝ) (j : ℕ) : ℝ :=
  t ^ (2 * (j - 1)) * (t / (1 + t)) ^ 2

/--
Algebraic normalization of the side-gap formula, with larger neighbour q and
smaller neighbour p = q * t^2. This is not a proof of the geometric upper bound.
-/
public theorem sideGapBound_eq_pairFormula {t : ℝ} (ht : 0 < t) (j : ℕ) :
    let q := t ^ (2 * (j - 1))
    let p := q * t ^ 2
    sideGapBound t j = p * q / (Real.sqrt p + Real.sqrt q) ^ 2 := by
  let q := t ^ (2 * (j - 1))
  change q * (t / (1 + t)) ^ 2 = (q * t ^ 2) * q /
    (Real.sqrt (q * t ^ 2) + Real.sqrt q) ^ 2
  have hq : 0 < q := pow_pos ht _
  rw [Real.sqrt_mul hq.le, Real.sqrt_sq ht.le]
  have hsq : (Real.sqrt q * t + Real.sqrt q) ^ 2 = q * (1 + t) ^ 2 := calc
    _ = (Real.sqrt q) ^ 2 * (1 + t) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hq.le]
  rw [hsq]
  have hden : 1 + t ≠ 0 := by linarith only [ht]
  field_simp [hq.ne', hden]

/-- The comparison uses the same exponent as the normalized corner radius. -/
public theorem nextCornerRadius_eq_pow (t : ℝ) (m : ℕ) :
    nextCornerRadius t m = t ^ (2 * (m + 1)) := by
  rw [nextCornerRadius, ← pow_mul, Nat.mul_comm (m + 1) 2]

private theorem sq_le_of_small_count {v w : ℝ} {m : ℕ}
    (hv : 0 < v ∧ v < 1) (hm : m ≤ 1) (h : v ^ (m + 1) ≤ w) : v ^ 2 ≤ w := by
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with rfl | rfl
  · have hh : v ^ 2 ≤ v := by
      nlinarith only [mul_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)]
    exact hh.trans (by simpa using h)
  · simpa using h

/-- If the gap's corner has one disc, the proposed competition is impossible. -/
private theorem no_tie_one {x y z : ℝ} (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hshape : x * y + y * z + z * x = 1)
    (hxw : x ^ 2 ≤ x / (1 + x)) (hyw : y ^ 2 ≤ x / (1 + x))
    (hzw : z ≤ x / (1 + x)) : False := by
  have hden : 0 < 1 + x := by linarith only [hx.1]
  have hdiv : x ^ 2 * (1 + x) ≤ x := (le_div_iff₀ hden).mp hxw
  have hprod : x * (1 + x) ≤ 1 := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h hx.1
    nlinarith only [hdiv, hm]
  have hxlt : x < 2 / 3 := by
    by_contra! h
    have hh : (2 / 3 : ℝ) ^ 2 ≤ x ^ 2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hx.1.le).mpr h
    nlinarith only [hprod, h, hh]
  have hw : x / (1 + x) < 2 / 5 :=
    (div_lt_iff₀ hden).2 (by linarith only [hxlt])
  have hylt : y < 2 / 3 := by
    by_contra! h
    have hh : (2 / 3 : ℝ) ^ 2 ≤ y ^ 2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hy.1.le).mpr h
    linarith only [hh, hyw, hw]
  have hzlt : z < 2 / 5 := hzw.trans_lt hw
  have hxy := mul_le_mul hxlt.le hylt.le hy.1.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hyz := mul_le_mul hylt.le hzlt.le hz.1.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hzx := mul_le_mul hzlt.le hxlt.le hx.1.le (by norm_num : (0 : ℝ) ≤ 2 / 5)
  nlinarith only [hshape, hxy, hyz, hzx]

/-- If the gap's corner already has two discs, both other corners are empty. -/
private theorem no_tie_two {x y z : ℝ} (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hshape : x * y + y * z + z * x = 1)
    (hxw : x ^ 3 ≤ x / (1 + x)) (hyw : y ≤ x / (1 + x))
    (hzw : z ≤ x / (1 + x)) : False := by
  have hden : 0 < 1 + x := by linarith only [hx.1]
  have hdiv : x ^ 3 * (1 + x) ≤ x := (le_div_iff₀ hden).mp hxw
  have hprod : x ^ 2 * (1 + x) ≤ 1 := by
    by_contra! h
    have hm := mul_lt_mul_of_pos_left h hx.1
    nlinarith only [hdiv, hm]
  have hxlt : x < 4 / 5 := by
    by_contra! h
    have hh : (4 / 5 : ℝ) ^ 2 ≤ x ^ 2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hx.1.le).mpr h
    have hm := mul_le_mul hh (show (1 : ℝ) + 4 / 5 ≤ 1 + x by linarith only [h])
      (by norm_num : (0 : ℝ) ≤ 1 + 4 / 5) (sq_nonneg x)
    linarith only [hm, hprod]
  have hw : x / (1 + x) < 4 / 9 :=
    (div_lt_iff₀ hden).2 (by linarith only [hxlt])
  have hylt : y < 4 / 9 := hyw.trans_lt hw
  have hzlt : z < 4 / 9 := hzw.trans_lt hw
  have hxy := mul_le_mul hxlt.le hylt.le hy.1.le (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hyz := mul_le_mul hylt.le hzlt.le hz.1.le (by norm_num : (0 : ℝ) ≤ 4 / 9)
  have hzx := mul_le_mul hzlt.le hxlt.le hx.1.le (by norm_num : (0 : ℝ) ≤ 4 / 9)
  nlinarith only [hshape, hxy, hyz, hzx]

private theorem no_tie_root {x y z : ℝ} (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hshape : x * y + y * z + z * x = 1) {mx my mz : ℕ}
    (hm : mx + my + mz ≤ 2) (hused : 0 < mx)
    (h1 : x ^ (mx + 1) ≤ x / (1 + x))
    (h2 : y ^ (my + 1) ≤ x / (1 + x))
    (h3 : z ^ (mz + 1) ≤ x / (1 + x)) : False := by
  have hmx : mx = 1 ∨ mx = 2 := by omega
  rcases hmx with rfl | rfl
  · have hcases : mz = 0 ∨ my = 0 := by omega
    rcases hcases with hzero | hzero
    · exact no_tie_one hx hy hz hshape h1
        (sq_le_of_small_count hy (by omega) h2) (by simpa [hzero] using h3)
    · have hswap : x * z + z * y + y * x = 1 := calc
        _ = x * y + y * z + z * x := by ring
        _ = _ := hshape
      exact no_tie_one hx hz hy hswap h1
        (sq_le_of_small_count hz (by omega) h3) (by simpa [hzero] using h2)
  · have hy0 : my = 0 := by omega
    have hz0 : mz = 0 := by omega
    exact no_tie_two hx hy hz hshape h1 (by simpa [hy0] using h2) (by simpa [hz0] using h3)

private theorem first_gap_lt_one_next {x y z : ℝ} (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1)
    (hshape : x * y + y * z + z * x = 1) {mx my mz : ℕ}
    (hm : mx + my + mz ≤ 2) (hused : 0 < mx) :
    (x / (1 + x)) ^ 2 < nextCornerRadius x mx ∨
      (x / (1 + x)) ^ 2 < nextCornerRadius y my ∨
      (x / (1 + x)) ^ 2 < nextCornerRadius z mz := by
  by_contra! h
  have hnon : 0 ≤ x / (1 + x) := div_nonneg hx.1.le (by linarith only [hx.1])
  exact no_tie_root hx hy hz hshape hm hused
    ((sq_le_sq₀ (pow_nonneg hx.1.le _) hnon).mp h.1)
    ((sq_le_sq₀ (pow_nonneg hy.1.le _) hnon).mp h.2.1)
    ((sq_le_sq₀ (pow_nonneg hz.1.le _) hnon).mp h.2.2)

private theorem later_gap_le_first {t : ℝ} (ht : 0 < t ∧ t < 1) (j : ℕ) :
    sideGapBound t j ≤ (t / (1 + t)) ^ 2 := by
  have hp : t ^ (2 * (j - 1)) ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  simpa only [sideGapBound, one_mul] using
    mul_le_mul_of_nonneg_right hp (sq_nonneg (t / (1 + t)))

/--
Every existing side-gap upper bound through the fourth move is strictly
beaten by some next corner candidate. The incumbent allocations are
arbitrary, not restricted to a greedy ordering. Both sides of the same
pair have the same bound in this comparison.
-/
public theorem sideGap_lt_some_nextCorner (t : Fin 3 → ℝ) (m : Fin 3 → ℕ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) (hs : ShapeIdentity t)
    (hm : (∑ i, m i) ≤ 2) (i : Fin 3) (j : ℕ) (hj : 1 ≤ j) (hpair : j ≤ m i) :
    ∃ k : Fin 3, sideGapBound (t i) j < nextCornerRadius (t k) (m k) := by
  have hsum : m 0 + m 1 + m 2 ≤ 2 := by simpa only [Fin.sum_univ_three] using hm
  have hi : 0 < m i := by omega
  have compare (a b c : Fin 3)
      (hshape : t a * t b + t b * t c + t c * t a = 1)
      (hcount : m a + m b + m c ≤ 2) (ha : 0 < m a) :
      ∃ k : Fin 3, sideGapBound (t a) j < nextCornerRadius (t k) (m k) := by
    have hupper := later_gap_le_first (ht a) j
    rcases first_gap_lt_one_next (ht a) (ht b) (ht c) hshape hcount ha with ha' | hb' | hc'
    · exact ⟨a, hupper.trans_lt ha'⟩
    · exact ⟨b, hupper.trans_lt hb'⟩
    · exact ⟨c, hupper.trans_lt hc'⟩
  unfold ShapeIdentity at hs
  fin_cases i
  · exact compare 0 1 2 hs hsum hi
  · exact compare 1 2 0 (by linarith only [hs]) (by omega) hi
  · exact compare 2 0 1 (by linarith only [hs]) (by omega) hi

/-- All side gaps lose to the maximum corner value, regardless of which tie wins. -/
public theorem sideGap_lt_any_maximizing_corner (t : Fin 3 → ℝ) (m : Fin 3 → ℕ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) (hs : ShapeIdentity t)
    (hm : (∑ i, m i) ≤ 2) (i : Fin 3) (j : ℕ) (hj : 1 ≤ j) (hpair : j ≤ m i)
    (best : Fin 3) (hbest : ∀ k, nextCornerRadius (t k) (m k) ≤ nextCornerRadius (t best) (m best)) :
    sideGapBound (t i) j < nextCornerRadius (t best) (m best) := by
  obtain ⟨k, hk⟩ := sideGap_lt_some_nextCorner t m ht hs hm i j hj hpair
  exact hk.trans_le (hbest k)

/--
The bound of two incumbents matters: for the indicated rational shape
parameters, one disc in each corner gives a side-gap formula strictly
larger than all three next corner radii. This is only an arithmetic test
of the comparison boundary, not a claim about an actual optimal packing.
-/
public theorem three_incumbents_arithmetic_boundary :
    ∃ (t : Fin 3 → ℝ) (m : Fin 3 → ℕ),
      (∀ i, 0 < t i ∧ t i < 1) ∧ ShapeIdentity t ∧ (∑ i, m i) = 3 ∧
      1 ≤ m 0 ∧ ∀ k, nextCornerRadius (t k) (m k) < sideGapBound (t 0) 1 := by
  let t : Fin 3 → ℝ := fun i => if i = 0 then 33 / 56 else 4 / 7
  refine ⟨t, fun _ => 1, ?_, ?_, ?_, by decide, ?_⟩
  · intro i
    fin_cases i <;> norm_num [t]
  · norm_num [ShapeIdentity, t]
  · simp
  · intro k
    fin_cases k <;> norm_num [nextCornerRadius, sideGapBound, t]

end MelissenStatement.G4Comparison

#print axioms MelissenStatement.G4Comparison.shape_of_positive_angles
#print axioms MelissenStatement.G4Comparison.sideGapBound_eq_pairFormula
#print axioms MelissenStatement.G4Comparison.sideGap_lt_some_nextCorner
#print axioms MelissenStatement.G4Comparison.sideGap_lt_any_maximizing_corner
#print axioms MelissenStatement.G4Comparison.three_incumbents_arithmetic_boundary
