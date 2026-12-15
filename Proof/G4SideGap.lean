module

public import G4Comparison
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The coordinate radius upper bound in a side trapezoid (G4 §4)

Use explicit Euclidean squared distance in coordinates (not the product
metric on a type of pairs). Nothing in a candidate's hypotheses says that
it touches either of its two neighbours or the common bottom line.
-/

namespace MelissenStatement.G4SideGap

public structure Point where
  x : ℝ
  y : ℝ

public def Point.sqDist (u v : Point) : ℝ :=
  (u.x - v.x) ^ 2 + (u.y - v.y) ^ 2

/--
The adjacent discs have radii `p ≤ q` and centres `(0,p)`, `(width,q)`.
The equation for positive width expresses their mutual tangency.
-/
public structure Trapezoid where
  p : ℝ
  q : ℝ
  width : ℝ
  p_pos : 0 < p
  p_le_q : p ≤ q
  width_pos : 0 < width
  width_sq : width ^ 2 = 4 * p * q

public def Trapezoid.P (s : Trapezoid) : Point := ⟨0, s.p⟩
public def Trapezoid.Q (s : Trapezoid) : Point := ⟨s.width, s.q⟩

/-- The whole closed trapezoid, including its sloping top and vertical ends. -/
public def Trapezoid.Contains (s : Trapezoid) (u : Point) : Prop :=
  0 ≤ u.x ∧ u.x ≤ s.width ∧ 0 ≤ u.y ∧
    s.width * (u.y - s.p) ≤ (s.q - s.p) * u.x

/-- The height of the contact point of the two adjacent discs. -/
public noncomputable def Trapezoid.height (s : Trapezoid) : ℝ :=
  2 * s.p * s.q / (s.p + s.q)

public noncomputable def Trapezoid.gapRadius (s : Trapezoid) : ℝ :=
  s.p * s.q / (Real.sqrt s.p + Real.sqrt s.q) ^ 2

public structure Disk where
  center : Point
  radius : ℝ
  radius_pos : 0 < radius

/-- Containment of the whole closed candidate disk, not just its centre. -/
public def Disk.InCell (d : Disk) (s : Trapezoid) : Prop :=
  ∀ u : Point, u.sqDist d.center ≤ d.radius ^ 2 → s.Contains u

/-- Squared centre-distance separation; equality allows exterior tangency. -/
public def Disk.Separated (d : Disk) (s : Trapezoid) : Prop :=
  (s.p + d.radius) ^ 2 ≤ d.center.sqDist s.P ∧
    (s.q + d.radius) ^ 2 ≤ d.center.sqDist s.Q

private theorem Trapezoid.q_pos (s : Trapezoid) : 0 < s.q := s.p_pos.trans_le s.p_le_q

private theorem Trapezoid.right_bound {s : Trapezoid} {u : Point} (hu : s.Contains u) :
    (s.q - s.p) * (s.width - u.x) ≤ s.width * (s.q - u.y) := by
  nlinarith only [hu.2.2.2]

private theorem Trapezoid.y_le_q {s : Trapezoid} {u : Point} (hu : s.Contains u) : u.y ≤ s.q := by
  by_contra! h
  have hn := mul_neg_of_pos_of_neg s.width_pos (sub_neg.mpr h)
  have hl := mul_nonneg (sub_nonneg.mpr s.p_le_q) (sub_nonneg.mpr hu.2.1)
  linarith only [s.right_bound hu, hl, hn]

/--
Every point of the trapezoid strictly above the two discs' contact height
lies strictly in the larger disc. This includes the allowed input case
`p = q`: there is no such point in that case.
-/
public theorem Trapezoid.point_above_height_in_QInterior {s : Trapezoid} {u : Point}
    (hu : s.Contains u) (hhigh : s.height < u.y) :
    u.sqDist s.Q < s.q ^ 2 := by
  have hqp : 0 ≤ s.q - s.p := sub_nonneg.mpr s.p_le_q
  have hx : 0 ≤ s.width - u.x := sub_nonneg.mpr hu.2.1
  have hy : 0 ≤ s.q - u.y := sub_nonneg.mpr (s.y_le_q hu)
  have hden : 0 < s.p + s.q := add_pos s.p_pos s.q_pos
  have hsmall : 2 * s.p * s.q < u.y * (s.p + s.q) := (div_lt_iff₀ hden).mp hhigh
  have hn : 0 ≤ (s.p + s.q) * (s.q - u.y) := mul_nonneg hden.le hy
  have hstrict : (s.p + s.q) * (s.q - u.y) < s.q * (s.q - s.p) := by
    nlinarith only [hsmall]
  have hsquare1 :=
    (sq_le_sq₀ (mul_nonneg hqp hx) (mul_nonneg s.width_pos.le hy)).mpr (s.right_bound hu)
  have hsquare2 :
      ((s.p + s.q) * (s.q - u.y)) ^ 2 < (s.q * (s.q - s.p)) ^ 2 :=
    (sq_lt_sq₀ hn (mul_nonneg s.q_pos.le hqp)).mpr hstrict
  have hwidth : s.width ^ 2 + (s.q - s.p) ^ 2 = (s.p + s.q) ^ 2 := by
    nlinarith only [s.width_sq]
  have hdist :
      (s.q - s.p) ^ 2 * u.sqDist s.Q ≤ (s.p + s.q) ^ 2 * (s.q - u.y) ^ 2 := by
    calc
      _ ≤ s.width ^ 2 * (s.q - u.y) ^ 2 + (s.q - s.p) ^ 2 * (s.q - u.y) ^ 2 := by
        unfold Point.sqDist Trapezoid.Q
        dsimp
        nlinarith only [hsquare1]
      _ = (s.width ^ 2 + (s.q - s.p) ^ 2) * (s.q - u.y) ^ 2 := by ring
      _ = _ := by rw [hwidth]
  have hlast :
      (s.q - s.p) ^ 2 * u.sqDist s.Q < (s.q - s.p) ^ 2 * s.q ^ 2 :=
    hdist.trans_lt (by nlinarith only [hsquare2])
  by_contra! h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h (sq_nonneg _))) hlast

private theorem Trapezoid.height_le_two_p (s : Trapezoid) : s.height ≤ 2 * s.p := by
  apply (div_le_iff₀ (add_pos s.p_pos s.q_pos)).mpr
  nlinarith only [sq_nonneg s.p]

/--
The uppermost point of any contained and separated candidate is at or below
the contact height. No hypothesis locates the centre on the bottom line.
-/
public theorem Disk.top_le_height {s : Trapezoid} {d : Disk}
    (hf : d.InCell s) (hs : d.Separated s) : d.center.y + d.radius ≤ s.height := by
  let u : Point := ⟨d.center.x, d.center.y + d.radius⟩
  have htop : s.Contains u := hf u (by dsimp [u, Point.sqDist]; ring_nf; exact le_rfl)
  have hc : s.Contains d.center := hf d.center (by simpa [Point.sqDist] using sq_nonneg d.radius)
  have hr := mul_pos d.radius_pos (add_pos_of_nonneg_of_pos hc.2.2.1 d.radius_pos)
  by_contra! hh
  have hinside := Trapezoid.point_above_height_in_QInterior htop hh
  have hsep := hs.2
  dsimp [u, Point.sqDist, Trapezoid.Q] at hinside hsep
  nlinarith only [hinside, hsep, hr]

/--
Pure coordinate distance estimate once the centre height is in the band
`r ≤ y ≤ 2p - r`. Both centre-distance inequalities are non-strict.
-/
private theorem radius_upper_from_band {s : Trapezoid} {x y r : ℝ}
    (hr : 0 < r) (hx0 : 0 ≤ x) (hx1 : x ≤ s.width)
    (hlow : r ≤ y) (hhigh : y + r ≤ 2 * s.p)
    (hP : (s.p + r) ^ 2 ≤ x ^ 2 + (y - s.p) ^ 2)
    (hQ : (s.q + r) ^ 2 ≤ (x - s.width) ^ 2 + (y - s.q) ^ 2) :
    r ≤ s.gapRadius := by
  have hp' : 0 ≤ 2 * s.p - r - y := by linarith only [hhigh]
  have hq' : 0 ≤ 2 * s.q - r - y := by linarith only [hhigh, s.p_le_q]
  have hp_sq : (y - s.p) ^ 2 ≤ (s.p - r) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) hp']
  have hq_sq : (y - s.q) ^ 2 ≤ (s.q - r) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) hq']
  have hxP : 4 * s.p * r ≤ x ^ 2 := by nlinarith only [hP, hp_sq]
  have hxQ : 4 * s.q * r ≤ (s.width - x) ^ 2 := by nlinarith only [hQ, hq_sq]
  have hsqrt_sq (v : ℝ) (hv : 0 ≤ v) :
      (2 * Real.sqrt v * Real.sqrt r) ^ 2 = 4 * v * r := calc
    _ = 4 * (Real.sqrt v) ^ 2 * (Real.sqrt r) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hv, Real.sq_sqrt hr.le]
  have hp0 : 0 ≤ 2 * Real.sqrt s.p * Real.sqrt r := by positivity
  have hq0 : 0 ≤ 2 * Real.sqrt s.q * Real.sqrt r := by positivity
  have hleft : 2 * Real.sqrt s.p * Real.sqrt r ≤ x :=
    (sq_le_sq₀ hp0 hx0).mp (by rwa [hsqrt_sq s.p s.p_pos.le])
  have hright : 2 * Real.sqrt s.q * Real.sqrt r ≤ s.width - x :=
    (sq_le_sq₀ hq0 (sub_nonneg.mpr hx1)).mp (by rwa [hsqrt_sq s.q s.q_pos.le])
  have hsum : 2 * (Real.sqrt s.p + Real.sqrt s.q) * Real.sqrt r ≤ s.width := by
    nlinarith only [hleft, hright]
  have hsum0 : 0 ≤ 2 * (Real.sqrt s.p + Real.sqrt s.q) * Real.sqrt r := by positivity
  have hsq := (sq_le_sq₀ hsum0 s.width_pos.le).mpr hsum
  have hnorm :
      (2 * (Real.sqrt s.p + Real.sqrt s.q) * Real.sqrt r) ^ 2 =
        4 * (r * (Real.sqrt s.p + Real.sqrt s.q) ^ 2) := calc
    _ = 4 * ((Real.sqrt r) ^ 2 * (Real.sqrt s.p + Real.sqrt s.q) ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt hr.le]
  rw [hnorm, s.width_sq] at hsq
  have hden : 0 < (Real.sqrt s.p + Real.sqrt s.q) ^ 2 :=
    sq_pos_of_pos (add_pos (Real.sqrt_pos.2 s.p_pos) (Real.sqrt_pos.2 s.q_pos))
  exact (le_div_iff₀ hden).mpr (by linarith only [hsq])

/-- G4 §4, the geometric upper bound for arbitrary candidate centres. -/
public theorem Disk.radius_le_gapRadius {s : Trapezoid} {d : Disk}
    (hf : d.InCell s) (hs : d.Separated s) : d.radius ≤ s.gapRadius := by
  let b : Point := ⟨d.center.x, d.center.y - d.radius⟩
  have hb : s.Contains b := hf b (by dsimp [b, Point.sqDist]; ring_nf; exact le_rfl)
  have hc : s.Contains d.center := hf d.center (by simpa [Point.sqDist] using sq_nonneg d.radius)
  refine radius_upper_from_band d.radius_pos hc.1 hc.2.1 ?_
    ((d.top_le_height hf hs).trans s.height_le_two_p) ?_ ?_
  · have h0 : 0 ≤ d.center.y - d.radius := hb.2.2.1
    linarith only [h0]
  · simpa [Point.sqDist, Trapezoid.P] using hs.1
  · exact hs.2

/--
Local connector to the already proved G4 comparison. The two neighbour
radii and the cell must have been identified beforehand.
-/
public theorem side_disk_lt_any_maximizing_corner
    (s : Trapezoid) (d : Disk) (hf : d.InCell s) (hsep : d.Separated s)
    (t : Fin 3 → ℝ) (m : Fin 3 → ℕ)
    (ht : ∀ i, 0 < t i ∧ t i < 1) (hs : G4Comparison.ShapeIdentity t)
    (hm : (∑ i, m i) ≤ 2) (i : Fin 3) (j : ℕ) (hj : 1 ≤ j) (hpair : j ≤ m i)
    (hq : s.q = t i ^ (2 * (j - 1))) (hp : s.p = s.q * t i ^ 2)
    (best : Fin 3) (hbest : ∀ k, G4Comparison.nextCornerRadius (t k) (m k) ≤
      G4Comparison.nextCornerRadius (t best) (m best)) :
    d.radius < G4Comparison.nextCornerRadius (t best) (m best) := by
  calc
    _ ≤ s.gapRadius := d.radius_le_gapRadius hf hsep
    _ = G4Comparison.sideGapBound (t i) j := by
      simpa [Trapezoid.gapRadius, hp, hq] using
        (G4Comparison.sideGapBound_eq_pairFormula (ht i).1 j).symm
    _ < _ := G4Comparison.sideGap_lt_any_maximizing_corner t m ht hs hm i j hj hpair best hbest

end MelissenStatement.G4SideGap

#print axioms MelissenStatement.G4SideGap.Trapezoid.point_above_height_in_QInterior
#print axioms MelissenStatement.G4SideGap.Disk.top_le_height
#print axioms MelissenStatement.G4SideGap.Disk.radius_le_gapRadius
#print axioms MelissenStatement.G4SideGap.side_disk_lt_any_maximizing_corner
