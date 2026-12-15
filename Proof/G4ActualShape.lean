module

public import G4NextAngular
import all Statement
import all G4InitialKites
import all G4ActualSideGap
import all G4CornerMaximum
import all G4KiteBands
import all G4Comparison
import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relate the actual corner scale to the positive angle parameter used in arithmetic G4. -/
namespace MelissenStatement.G4Kites

open Set Finset EuclideanGeometry
open scoped RealInnerProductSpace

private noncomputable def vertexAngle (T : Triangle) (i : Fin 3) : ℝ :=
  ∠ (T.vertices (i+1)) (T.vertices i) (T.vertices (i+2))

private theorem vertexAngle_sum (T : Triangle) :
    vertexAngle T 0 + vertexAngle T 1 + vertexAngle T 2 = Real.pi := by
  change ∠ (T.vertices 1) (T.vertices 0) (T.vertices 2) +
    ∠ (T.vertices 2) (T.vertices 1) (T.vertices 0) +
      ∠ (T.vertices 0) (T.vertices 2) (T.vertices 1) = Real.pi
  have h := angle_add_angle_add_angle_eq_pi (T.vertices 2)
    (T.nondegenerate.injective.ne (show (0 : Fin 3) ≠ 1 by decide))
  linarith only [h]

private theorem corner_halfAngle_sine (T : Triangle) (i : Fin 3) :
    Real.sin (vertexAngle T i / 2) * cornerLength T i = (initialDisk T).radius := by
  let j : Fin 3 := i+1
  let k : Fin 3 := i+2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  let I := (initialDisk T).center
  let Q := contact T k
  let V := T.vertices i
  have horth : ∠ I Q V = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    change ⟪up T k, V-Q⟫ = 0
    have he : V-Q = -(along T i k) := by simp [V, Q, along]
    rw [he, inner_neg_right, real_inner_comm, along_up_inner_zero T hik, neg_zero]
  have ht := (asSimplex T).sbtw_touchpoint_empty hik hij hjk.symm
  have hangle : ∠ Q V I = vertexAngle T i / 2 :=
    (ht.angle_eq_left I).trans ((asSimplex T).angle_incenter_eq_angle_div_two hij hik hjk)
  have hs := sin_angle_mul_dist_of_angle_eq_pi_div_two horth
  rw [hangle, dist_comm I V] at hs
  exact hs.trans ((asSimplex T).dist_incenter k)

private theorem vertexAngle_pos (T : Triangle) (i : Fin 3) : 0 < vertexAngle T i := by
  by_contra! h
  have hz : vertexAngle T i = 0 := le_antisymm h (angle_nonneg _ _ _)
  have hc := corner_halfAngle_sine T i
  simp only [hz, zero_div, Real.sin_zero, zero_mul] at hc
  exact (initialDisk T).radius_pos.ne' hc.symm

private theorem vertexAngle_lt_pi (T : Triangle) (i : Fin 3) : vertexAngle T i < Real.pi := by
  have hs := vertexAngle_sum T
  fin_cases i
  · change vertexAngle T 0 < Real.pi
    linarith only [hs, vertexAngle_pos T 1, vertexAngle_pos T 2]
  · change vertexAngle T 1 < Real.pi
    linarith only [hs, vertexAngle_pos T 0, vertexAngle_pos T 2]
  · change vertexAngle T 2 < Real.pi
    linarith only [hs, vertexAngle_pos T 0, vertexAngle_pos T 1]

private theorem quarter_complement_tan_sq (A : ℝ) (hA : 0 < A) (hπ : A < Real.pi) :
    (Real.tan ((Real.pi-A)/4))^2 = (1 - Real.sin (A/2))/(1 + Real.sin (A/2)) := by
  let u := (Real.pi-A)/4
  have hu0 : 0 < u := by dsimp [u]; linarith only [hπ]
  have hu1 : u < Real.pi/2 := by dsimp [u]; linarith only [hA, Real.pi_pos]
  have hc : Real.cos u ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hu0, Real.pi_pos], hu1⟩).ne'
  have hdouble : Real.cos (2*u) = Real.sin (A/2) := by
    rw [show 2*u = Real.pi/2 - A/2 by dsimp [u]; ring, Real.cos_pi_div_two_sub]
  have hcos : 1 + Real.sin (A/2) = 2*(Real.cos u)^2 := by
    rw [← hdouble, Real.cos_two_mul]
    ring
  have hsin : 1 - Real.sin (A/2) = 2*(Real.sin u)^2 := by
    rw [← hdouble, Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq u]
  change (Real.tan u)^2 = _
  rw [hcos, hsin, Real.tan_eq_sin_div_cos, div_pow]
  field_simp [hc]

/-- The comparison parameter associated with an actual triangle. -/
public noncomputable def cornerParameter (T : Triangle) (i : Fin 3) : ℝ :=
  Real.sqrt (cornerScale T i)

public theorem cornerParameter_sq (T : Triangle) (i : Fin 3) :
    cornerParameter T i ^ 2 = cornerScale T i :=
  Real.sq_sqrt (cornerScale_pos T i).le

private theorem cornerParameter_eq_angle (T : Triangle) (i : Fin 3) :
    cornerParameter T i = G4Comparison.angleParameter (vertexAngle T i) := by
  let A := vertexAngle T i
  let B := cornerLength T i
  let R := (initialDisk T).radius
  have hB : 0 < B := cornerLength_pos T i
  have hR : 0 < R := (initialDisk T).radius_pos
  have hS := corner_halfAngle_sine T i
  have hsin : 0 ≤ Real.sin (A/2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have hp : 0 < A := vertexAngle_pos T i
      linarith only [hp]
    · have hl : A < Real.pi := vertexAngle_lt_pi T i
      linarith only [hl, Real.pi_pos]
  have he : cornerScale T i = (Real.tan ((Real.pi-A)/4))^2 := by
    rw [quarter_complement_tan_sq A (vertexAngle_pos T i) (vertexAngle_lt_pi T i)]
    change (B-R)/(B+R) = _
    apply (div_eq_div_iff (add_pos hB hR).ne' (add_pos_of_pos_of_nonneg zero_lt_one hsin).ne').2
    change Real.sin (A/2) * B = R at hS
    nlinarith only [hS]
  have ht : 0 < G4Comparison.angleParameter (vertexAngle T i) :=
    ((G4Comparison.shape_of_positive_angles (vertexAngle T) (vertexAngle_pos T) (vertexAngle_sum T)).1 i).1
  have ht' : 0 ≤ Real.tan ((Real.pi-A)/4) := ht.le
  unfold cornerParameter
  rw [he, Real.sqrt_sq ht']
  rfl

/-- The arithmetic shape identity holds for the actual Euclidean triangle and corner radii. -/
public theorem actual_corner_shape (T : Triangle) :
    (∀ i, 0 < cornerParameter T i ∧ cornerParameter T i < 1) ∧
      G4Comparison.ShapeIdentity (cornerParameter T) := by
  have he : cornerParameter T = fun i => G4Comparison.angleParameter (vertexAngle T i) :=
    funext (cornerParameter_eq_angle T)
  rw [he]
  exact G4Comparison.shape_of_positive_angles (vertexAngle T) (vertexAngle_pos T) (vertexAngle_sum T)

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.cornerParameter_sq
#print axioms MelissenStatement.G4Kites.actual_corner_shape
