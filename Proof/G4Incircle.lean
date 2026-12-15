module

public import G4InitialKites
import all Statement
import all G4KiteWeights
import all G4InitialKites
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The first greedy step in the actual plane, without a contact hypothesis. -/
namespace MelissenStatement.G4Kites

open Set Finset EuclideanGeometry
open scoped RealInnerProductSpace

public noncomputable def faceDistance (T : Triangle) (i : Fin 3) : Plane → ℝ :=
  (asSimplex T).signedInfDist i

private noncomputable abbrev facePlane (T : Triangle) (i : Fin 3) : AffineSubspace ℝ Plane :=
  affineSpan ℝ ((asSimplex T).points '' {i}ᶜ)

private noncomputable def faceFoot (T : Triangle) (i : Fin 3) : Plane :=
  (orthogonalProjection (facePlane T i) (T.vertices i) : Plane)

private noncomputable def faceNormal (T : Triangle) (i : Fin 3) : Plane :=
  T.vertices i - faceFoot T i

private theorem faceNormal_ne_zero (T : Triangle) (i : Fin 3) : faceNormal T i ≠ 0 := by
  intro h
  have hv : T.vertices i = faceFoot T i := sub_eq_zero.mp h
  have hf : faceFoot T i ∈ facePlane T i := orthogonalProjection_mem _
  rw [← hv] at hf
  exact (fun hi : i ≠ i => hi rfl) ((asSimplex T).mem_affineSpan_image_iff.mp hf)

private theorem faceDistance_eq (T : Triangle) (i : Fin 3) (p : Plane) :
    faceDistance T i p = signedDist (faceNormal T i) (faceFoot T i) p := by
  unfold faceDistance Affine.Simplex.signedInfDist
  exact congrFun (congrArg DFunLike.coe
    (AffineSubspace.signedInfDist_eq_signedDist_of_mem
      (p := T.vertices i) (orthogonalProjection_mem (T.vertices i) :
        faceFoot T i ∈ facePlane T i))) p

public noncomputable def height (T : Triangle) (i : Fin 3) : ℝ :=
  faceDistance T i (T.vertices i)

public theorem faceDistance_at_weights (T : Triangle) (i : Fin 3) (w : Weights)
    (hw : ∑ j, w j = 1) : faceDistance T i (point T w) = w i * height T i := by
  change (asSimplex T).signedInfDist i (∑ j, w j • (asSimplex T).points j) =
    w i * (asSimplex T).signedInfDist i ((asSimplex T).points i)
  rw [← Finset.affineCombination_eq_linear_combination _ (asSimplex T).points _ hw,
    (asSimplex T).signedInfDist_affineCombination i hw, (asSimplex T).signedInfDist_apply_self i]

public theorem height_pos (T : Triangle) (i : Fin 3) : 0 < height T i := by
  rw [height, faceDistance_eq]
  have h : signedDist (faceNormal T i) (faceFoot T i) (T.vertices i) = ‖faceNormal T i‖ := by
    unfold faceNormal
    rw [← vsub_eq_sub, signedDist_vsub_self, dist_comm, dist_eq_norm_vsub Plane]
  rw [h]
  exact norm_pos_iff.mpr (faceNormal_ne_zero T i)

private theorem span_vertices (T : Triangle) : affineSpan ℝ (range T.vertices) = ⊤ := by
  apply (T.nondegenerate.affineSpan_eq_top_iff_card_eq_finrank_add_one).2
  simp [Plane, finrank_euclideanSpace]

private noncomputable def vertexBasis (T : Triangle) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨T.vertices, T.nondegenerate, span_vertices T⟩

private theorem basis_point (T : Triangle) (p : Plane) :
    point T (fun i => (vertexBasis T).coord i p) = p := by
  have h := (vertexBasis T).affineCombination_coord_eq_self p
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    ((vertexBasis T).sum_coord_apply_eq_one p)] at h
  exact h

/-- In the whole plane, the three inward signed distances cut out exactly the closed triangle. -/
public theorem mem_region_iff_faceDistance (T : Triangle) (p : Plane) :
    p ∈ T.region ↔ ∀ i, 0 ≤ faceDistance T i p := by
  rw [region_eq_point_image]
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    rw [faceDistance_at_weights T i w hw.2]
    exact mul_nonneg (hw.1 i) (height_pos T i).le
  · intro h
    let w : Weights := fun i => (vertexBasis T).coord i p
    have hsum : ∑ i, w i = 1 := (vertexBasis T).sum_coord_apply_eq_one p
    have hp : point T w = p := basis_point T p
    refine ⟨w, ⟨fun i => ?_, hsum⟩, hp⟩
    have hi := h i
    rw [← hp, faceDistance_at_weights T i w hsum] at hi
    exact nonneg_of_mul_nonneg_left hi (height_pos T i)

/-- Exact disk-containment criterion for all three faces (closed tangency is allowed). -/
public theorem inside_iff_faceDistance (T : Triangle) (d : Disc) :
    d.Inside T ↔ ∀ i, d.radius ≤ faceDistance T i d.center := by
  constructor
  · intro h i
    let v := NormedSpace.normalize (faceNormal T i)
    let y : Plane := (-d.radius) • v +ᵥ d.center
    have hv : ‖v‖ = 1 := NormedSpace.norm_normalize (faceNormal_ne_zero T i)
    have hy : y ∈ Metric.closedBall d.center d.radius := by
      rw [Metric.mem_closedBall]
      change dist ((-d.radius) • v +ᵥ d.center) d.center ≤ d.radius
      rw [dist_vadd_left, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos d.radius_pos, hv, mul_one]
    have hyy := (mem_region_iff_faceDistance T y).1 (h hy) i
    have he : faceDistance T i y = -d.radius + faceDistance T i d.center := by
      rw [faceDistance_eq, faceDistance_eq]
      change signedDist (faceNormal T i) (faceFoot T i) ((-d.radius) • v +ᵥ d.center) = _
      rw [signedDist_vadd_right]
      change ⟪v, (-d.radius) • v⟫ + _ = _
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
    linarith only [he, hyy]
  · intro h p hp
    refine (mem_region_iff_faceDistance T p).2 fun i => ?_
    have he := signedDist_triangle (faceNormal T i) (faceFoot T i) p d.center
    have hs := signedDist_le_dist (faceNormal T i) p d.center
    have hd := Metric.mem_closedBall.mp hp
    have hi := h i
    rw [faceDistance_eq] at hi ⊢
    linarith only [he, hs, hd, hi]

public theorem initialDisk_inside (T : Triangle) : (initialDisk T).Inside T := by
  apply (inside_iff_faceDistance T (initialDisk T)).2
  intro i
  exact ((asSimplex T).signedInfDist_incenter i).ge

private theorem incenter_weight_le_of_radius_ge (T : Triangle) (d : Disc)
    (hd : d.Inside T) (hr : (initialDisk T).radius ≤ d.radius) :
    ∀ i, (actualData T).center i ≤ (vertexBasis T).coord i d.center := by
  intro i
  let w : Weights := fun j => (vertexBasis T).coord j d.center
  have hw : ∑ j, w j = 1 := (vertexBasis T).sum_coord_apply_eq_one d.center
  have hp : point T w = d.center := basis_point T d.center
  have hu : faceDistance T i (initialDisk T).center = (initialDisk T).radius :=
    (asSimplex T).signedInfDist_incenter i
  have h : faceDistance T i (initialDisk T).center ≤ faceDistance T i d.center :=
    hu.trans_le (hr.trans ((inside_iff_faceDistance T d).1 hd i))
  rw [← actual_center, faceDistance_at_weights T i _ (actualData T).center_mem.2,
    ← hp, faceDistance_at_weights T i w hw] at h
  exact (mul_le_mul_iff_left₀ (height_pos T i)).mp h

/-- Any fitted disk of radius at least the inradius has the actual incenter. -/
public theorem center_eq_initial_of_radius_ge {T : Triangle} {d : Disc}
    (hd : d.Inside T) (hr : (initialDisk T).radius ≤ d.radius) :
    d.center = (initialDisk T).center := by
  classical
  let w : Weights := fun i => (vertexBasis T).coord i d.center
  have hw : ∑ i, w i = 1 := (vertexBasis T).sum_coord_apply_eq_one d.center
  have hle := incenter_weight_le_of_radius_ge T d hd hr
  have he : w = (actualData T).center := by
    funext i
    apply le_antisymm _ (hle i)
    by_contra! hi
    have hsum := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
    rw [(actualData T).center_mem.2, hw] at hsum
    exact (lt_irrefl _) hsum
  calc
    d.center = point T w := (basis_point T d.center).symm
    _ = (initialDisk T).center := by rw [he, actual_center]

public theorem radius_le_initial {T : Triangle} {d : Disc} (hd : d.Inside T) :
    d.radius ≤ (initialDisk T).radius := by
  by_contra! hr
  have hc := center_eq_initial_of_radius_ge hd hr.le
  have h := (inside_iff_faceDistance T d).1 hd 0
  rw [hc, show faceDistance T 0 (initialDisk T).center = (initialDisk T).radius from
    (asSimplex T).signedInfDist_incenter 0] at h
  exact hr.not_ge h

/-- The stated residual-region rule actually chooses the incircle at the first step. -/
public theorem first_step_maximal_iff (T : Triangle) (prior : Fin 0 → Disc) (d : Disc) :
    IsStepMaximal T prior d ↔ d = initialDisk T := by
  have hfit : FitsAfter T prior (initialDisk T) :=
    ⟨initialDisk_inside T, fun i => Fin.elim0 i⟩
  constructor
  · intro h
    have hr := h.2 (initialDisk T) hfit
    have he : d.radius = (initialDisk T).radius := le_antisymm (radius_le_initial h.1.1) hr
    have hc := center_eq_initial_of_radius_ge h.1.1 hr
    rcases d with ⟨p, r, hp⟩
    have hc' : p = (asSimplex T).incenter := hc
    have he' : r = (asSimplex T).inradius := he
    subst p
    subst r
    rfl
  · rintro rfl
    exact ⟨hfit, fun c hc => radius_le_initial hc.1⟩

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.mem_region_iff_faceDistance
#print axioms MelissenStatement.G4Kites.inside_iff_faceDistance
#print axioms MelissenStatement.G4Kites.initialDisk_inside
#print axioms MelissenStatement.G4Kites.radius_le_initial
#print axioms MelissenStatement.G4Kites.first_step_maximal_iff
