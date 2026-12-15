module

public import G4Incircle
public import G4KiteArcs
import all Statement
import all G4KiteWeights
import all G4InitialKites
import all G4KiteArcs
import all G4Incircle
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A maximum for each actual corner cell, without assuming a contact type. -/
namespace MelissenStatement.G4Kites

open Set Finset EuclideanGeometry

public noncomputable def cornerLength (T : Triangle) (i : Fin 3) : ℝ :=
  dist (T.vertices i) (initialDisk T).center

private theorem vertex_mem_adjacent_face (T : Triangle) {i j : Fin 3} (h : i ≠ j) :
    T.vertices i ∈ affineSpan ℝ (range ((asSimplex T).faceOpposite j).points) := by
  rw [Affine.Simplex.range_faceOpposite_points]
  exact subset_affineSpan ℝ _ ⟨i, by simpa using h, rfl⟩

private theorem touchpoint_ne_vertex (T : Triangle) {i j : Fin 3} (hij : i ≠ j) :
    (asSimplex T).touchpoint ∅ j ≠ T.vertices i := by
  have h : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k, hki, hkj⟩ := h
  intro he
  apply (asSimplex T).touchpoint_empty_notMem_affineSpan_of_ne hkj.symm
  rw [he]
  exact vertex_mem_adjacent_face T hki.symm

public theorem inradius_lt_cornerLength (T : Triangle) (i : Fin 3) :
    (initialDisk T).radius < cornerLength T i := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := by fin_cases i <;> decide
  have hproj : (asSimplex T).touchpoint ∅ j =
      (((asSimplex T).faceOpposite j).orthogonalProjectionSpan (initialDisk T).center : Plane) := by
    rw [Affine.Simplex.touchpoint, (asSimplex T).excenter_empty]
    rfl
  have hR : dist (initialDisk T).center ((asSimplex T).touchpoint ∅ j) =
      (initialDisk T).radius := (asSimplex T).dist_incenter j
  have he := ((asSimplex T).faceOpposite j).dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
    (initialDisk T).center (vertex_mem_adjacent_face T hj)
  rw [← hproj, hR] at he
  have hd : 0 < dist (T.vertices i) ((asSimplex T).touchpoint ∅ j) :=
    dist_pos.mpr (touchpoint_ne_vertex T hj).symm
  unfold cornerLength
  nlinarith only [he, hd, dist_nonneg (x := T.vertices i) (y := (initialDisk T).center),
    sq_pos_of_pos hd, (initialDisk T).radius_pos]

private theorem cornerLength_pos (T : Triangle) (i : Fin 3) : 0 < cornerLength T i :=
  (initialDisk T).radius_pos.trans (inradius_lt_cornerLength T i)

/-- The radius factor and the vertex-to-centre interpolation parameter coincide. -/
public noncomputable def cornerScale (T : Triangle) (i : Fin 3) : ℝ :=
  (cornerLength T i - (initialDisk T).radius) / (cornerLength T i + (initialDisk T).radius)

private theorem cornerScale_pos (T : Triangle) (i : Fin 3) : 0 < cornerScale T i :=
  div_pos (sub_pos.mpr (inradius_lt_cornerLength T i))
    (add_pos (cornerLength_pos T i) (initialDisk T).radius_pos)

private theorem cornerScale_lt_one (T : Triangle) (i : Fin 3) : cornerScale T i < 1 := by
  unfold cornerScale
  exact (div_lt_one (add_pos (cornerLength_pos T i) (initialDisk T).radius_pos)).2
    (by linarith only [(initialDisk T).radius_pos])

private theorem cornerScale_mul (T : Triangle) (i : Fin 3) :
    cornerScale T i * (cornerLength T i + (initialDisk T).radius) =
      cornerLength T i - (initialDisk T).radius :=
  div_mul_cancel₀ _ (add_pos (cornerLength_pos T i) (initialDisk T).radius_pos).ne'

/-- The candidate at the vertex-to-incenter scale. Its admissibility is proved below. -/
public noncomputable def cornerDisk (T : Triangle) (i : Fin 3) : Disc :=
  ⟨AffineMap.lineMap (T.vertices i) (initialDisk T).center (cornerScale T i),
    (initialDisk T).radius * cornerScale T i,
    mul_pos (initialDisk T).radius_pos (cornerScale_pos T i)⟩

private theorem distance_lineMap (a b p : Plane) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (AffineMap.lineMap a b u) p ≤ (1 - u) * dist a p + u * dist b p := by
  have h := ((AffineMap.id ℝ Plane) - AffineMap.const ℝ Plane p).apply_lineMap a b u
  change AffineMap.lineMap a b u - p = AffineMap.lineMap (a - p) (b - p) u at h
  simp only [dist_eq_norm]
  rw [h, AffineMap.lineMap_apply_module]
  refine (norm_add_le ((1 - u) • (a - p)) (u • (b - p))).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]

private theorem faceDistance_lineMap (T : Triangle) (i : Fin 3) (a b : Plane) (t : ℝ) :
    faceDistance T i (AffineMap.lineMap a b t) =
      (1 - t) * faceDistance T i a + t * faceDistance T i b := by
  unfold faceDistance
  rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]

private theorem faceDistance_center (T : Triangle) (i : Fin 3) :
    faceDistance T i (initialDisk T).center = (initialDisk T).radius :=
  (asSimplex T).signedInfDist_incenter i

/-- Each kite point is on a radial segment from the incenter to one adjacent edge. -/
private theorem kite_point_representation (T : Triangle) (i : Fin 3) (p : Plane)
    (hp : p ∈ (actualData T).kite T i) :
    ∃ (j : Fin 3) (u t : ℝ), j ≠ i ∧ u ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      let q := AffineMap.lineMap (T.vertices i) ((asSimplex T).touchpoint ∅ j) u
      faceDistance T j q = 0 ∧
        p = AffineMap.lineMap (initialDisk T).center q t := by
  let K := actualData T
  obtain ⟨⟨t, w⟩, ⟨ht, hw⟩, he⟩ := hp
  change t ∈ Icc (0 : ℝ) 1 at ht
  change w ∈ K.arc i at hw
  change point T (mix t K.center w) = p at he
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw.2
  have hf := faceDistance_at_weights T j.val w hw.1.2
  rw [hj.1, zero_mul] at hf
  have hw' : w ∈ {v : Weights | v ∈ SimplexWeights ∧ v j.val = 0 ∧ K.contact j.val i ≤ v i} :=
    ⟨hw.1, hj⟩
  rw [K.arc_piece j.property] at hw'
  obtain ⟨u, hu, hu_eq⟩ := hw'
  have hV : point T (vertexWeight i) = T.vertices i := by
    classical
    simp [point, vertexWeight, ite_smul]
  have hq : point T w = AffineMap.lineMap (T.vertices i) ((asSimplex T).touchpoint ∅ j.val) u := by
    rw [← hu_eq, point_mix, hV, actual_contact]
  refine ⟨j.val, u, t, j.property, hu, ht, ?_⟩
  dsimp only
  rw [← hq]
  rw [point_mix, actual_center] at he
  exact ⟨hf, he.symm⟩

private theorem disk_nonoverlap_iff (a b : Disc) :
    a.Nonoverlap b ↔ a.radius + b.radius ≤ dist a.center b.center :=
  disjoint_ball_ball_iff a.radius_pos b.radius_pos

/-- Upper bound with its equality case for all feasible centres in the actual kite. -/
public theorem radius_le_corner_of_center_in_kite {T : Triangle} {d : Disc} (i : Fin 3)
    (hf : FitsAfter T (fun _ : Fin 1 => initialDisk T) d)
    (hi : d.center ∈ (actualData T).kite T i) :
    d.radius ≤ (cornerDisk T i).radius ∧
      (d.radius = (cornerDisk T i).radius → d = cornerDisk T i) := by
  obtain ⟨j, u, t, _, hu, ht, hface, hcenter⟩ := kite_point_representation T i d.center hi
  let Q := AffineMap.lineMap (T.vertices i) ((asSimplex T).touchpoint ∅ j) u
  let R := (initialDisk T).radius
  let B := cornerLength T i
  let s := cornerScale T i
  have hR : 0 < R := (initialDisk T).radius_pos
  have hB : 0 < B := cornerLength_pos T i
  have hBR : R < B := inradius_lt_cornerLength T i
  have hts : s * (B + R) = B - R := cornerScale_mul T i
  change faceDistance T j Q = 0 at hface
  change d.center = AffineMap.lineMap (initialDisk T).center Q t at hcenter
  have hr : d.radius ≤ (1 - t) * R := by
    have hh := (inside_iff_faceDistance T d).1 hf.1 j
    rwa [hcenter, faceDistance_lineMap, faceDistance_center, hface, mul_zero, add_zero] at hh
  have hq : dist Q (initialDisk T).center ≤ (1 - u) * B + u * R := by
    have h := distance_lineMap (T.vertices i) ((asSimplex T).touchpoint ∅ j) (initialDisk T).center hu
    have hR' : dist (initialDisk T).center ((asSimplex T).touchpoint ∅ j) = R :=
      (asSimplex T).dist_incenter j
    rw [dist_comm ((asSimplex T).touchpoint ∅ j) _, hR'] at h
    exact h
  have hq' : dist Q (initialDisk T).center ≤ B := by
    nlinarith only [hq, mul_nonneg hu.1 (sub_nonneg.mpr hBR.le)]
  have hdist : R + d.radius ≤ t * dist Q (initialDisk T).center := by
    have hn := (disk_nonoverlap_iff _ _).1 (hf.2 (0 : Fin 1))
    rw [hcenter, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1,
      dist_comm (initialDisk T).center Q] at hn
    exact hn
  have hdt := hdist.trans (mul_le_mul_of_nonneg_left hq' ht.1)
  have h₁ : d.radius * (B + R) ≤ R * (B - R) := by
    nlinarith only [mul_le_mul_of_nonneg_left hdt hR.le,
      mul_le_mul_of_nonneg_left hr hB.le]
  have h₂ : d.radius ≤ R * s := by
    apply (le_of_mul_le_mul_right _ (add_pos hB hR))
    calc
      d.radius * (B + R) ≤ R * (B - R) := h₁
      _ = (R * s) * (B + R) := by rw [mul_assoc, hts]
  refine ⟨h₂, fun he => ?_⟩
  change d.radius = R * s at he
  have hts' : t = 1 - s := by
    apply le_antisymm
    · by_contra! hh
      have hk := mul_pos hR (sub_pos.mpr hh)
      nlinarith only [hr, he, hk]
    · by_contra! hh
      have hk := mul_pos hB (sub_pos.mpr hh)
      nlinarith only [hdt, he, hts, hk]
  have htpos : 0 < t := by rw [hts']; exact sub_pos.mpr (cornerScale_lt_one T i)
  have hu0 : u = 0 := by
    by_contra hne
    have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    have hlt : dist Q (initialDisk T).center < B := by
      nlinarith only [hq, mul_pos hup (sub_pos.mpr hBR)]
    have htB : t * B = R + R * s := by
      rw [hts']
      nlinarith only [hts]
    nlinarith only [hdist, he, htB, mul_pos htpos (sub_pos.mpr hlt)]
  have hceq : d.center = (cornerDisk T i).center := by
    change d.center = AffineMap.lineMap (T.vertices i) (initialDisk T).center s
    rw [hcenter, show Q = T.vertices i by rw [show Q = AffineMap.lineMap
      (T.vertices i) ((asSimplex T).touchpoint ∅ j) u from rfl, hu0, AffineMap.lineMap_apply_zero],
      hts', AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, sub_sub_cancel,
      add_comm]
  rcases d with ⟨p, r, hp⟩
  have hc' : p = AffineMap.lineMap (T.vertices i) (initialDisk T).center s := hceq
  have hr' : r = R * s := he
  subst p
  subst r
  rfl

public theorem cornerDisk_dist_incircle (T : Triangle) (i : Fin 3) :
    dist (initialDisk T).center (cornerDisk T i).center =
      (initialDisk T).radius + (cornerDisk T i).radius := by
  let R := (initialDisk T).radius
  let B := cornerLength T i
  let s := cornerScale T i
  change dist (initialDisk T).center (AffineMap.lineMap (T.vertices i) (initialDisk T).center s) =
    R + R * s
  rw [dist_right_lineMap, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (cornerScale_lt_one T i).le)]
  change (1 - s) * B = R + R * s
  nlinarith only [cornerScale_mul T i]

public theorem cornerDisk_faceDistance_adjacent (T : Triangle) {i j : Fin 3} (hij : i ≠ j) :
    faceDistance T j (cornerDisk T i).center = (cornerDisk T i).radius := by
  change faceDistance T j (AffineMap.lineMap (T.vertices i) (initialDisk T).center (cornerScale T i)) =
    (initialDisk T).radius * cornerScale T i
  have hvertex : faceDistance T j (T.vertices i) = 0 :=
    (asSimplex T).signedInfDist_apply_of_ne hij
  rw [faceDistance_lineMap, faceDistance_center, hvertex]
  ring

/-- The candidate meets the two adjacent sides, fits the opposite side, and touches the incircle. -/
public theorem cornerDisk_fits (T : Triangle) (i : Fin 3) :
    FitsAfter T (fun _ : Fin 1 => initialDisk T) (cornerDisk T i) := by
  let R := (initialDisk T).radius
  let s := cornerScale T i
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨(cornerScale_pos T i).le, (cornerScale_lt_one T i).le⟩
  refine ⟨(inside_iff_faceDistance T _).2 (fun j => ?_), fun _ => ?_⟩
  · change R * s ≤ faceDistance T j (AffineMap.lineMap (T.vertices i) (initialDisk T).center s)
    rw [faceDistance_lineMap, faceDistance_center]
    have hv : T.vertices i ∈ T.region := subset_convexHull ℝ (range T.vertices) ⟨i, rfl⟩
    have h := mul_nonneg (sub_nonneg.mpr hs.2) ((mem_region_iff_faceDistance T _).1 hv j)
    change 0 ≤ (1 - s) * faceDistance T j (T.vertices i) at h
    linarith only [h]
  · exact (disk_nonoverlap_iff _ _).2 (cornerDisk_dist_incircle T i).ge

/-- The axial candidate attains the bound inside its own labelled closed kite. -/
public theorem cornerDisk_in_own_kite (T : Triangle) (i : Fin 3) :
    Metric.closedBall (cornerDisk T i).center (cornerDisk T i).radius ⊆
      (actualData T).kite T i := by
  let K := actualData T
  let s := cornerScale T i
  let d := cornerDisk T i
  have hV : point T (vertexWeight i) = T.vertices i := by
    classical
    simp [point, vertexWeight, ite_smul]
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i := by fin_cases i <;> decide
  have hv : vertexWeight i ∈ K.arc i := by
    refine ⟨vertexWeight_mem i, Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩⟩
    change vertexWeight i k = 0 ∧ K.contact k i ≤ vertexWeight i i
    simpa [vertexWeight, hk] using weight_le_one (K.contact_mem k) i
  have ht : 1 - s ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (cornerScale_lt_one T i).le, sub_le_self _ (cornerScale_pos T i).le⟩
  have hi : d.center ∈ K.kite T i := by
    refine ⟨⟨1 - s, vertexWeight i⟩, ⟨ht, hv⟩, ?_⟩
    change point T (mix (1 - s) K.center (vertexWeight i)) =
      AffineMap.lineMap (T.vertices i) (initialDisk T).center s
    rw [point_mix, actual_center, hV, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, sub_sub_cancel, add_comm]
  obtain ⟨j, hj⟩ := after_actual_incircle_one_kite (cornerDisk_fits T i)
  by_cases he : i = j
  · simpa only [he] using hj
  · have hy : d.center ∈ K.kite T j := hj (Metric.mem_closedBall_self d.radius_pos.le)
    have hc := K.kite_meet T he ⟨hi, hy⟩
    have hcontact (k : Fin 3) : point T (K.contact k) ∈
        Metric.closedBall (initialDisk T).center (initialDisk T).radius := by
      rw [Metric.mem_closedBall, actual_contact T k, dist_comm]
      exact ((asSimplex T).dist_incenter k).le
    rw [actual_center] at hc
    have him := G4Cells.three_spokes_covered (initialDisk T) (fun k => point T (K.contact k))
      hcontact hc
    have h := Metric.mem_closedBall.mp him
    change dist (cornerDisk T i).center (initialDisk T).center ≤ (initialDisk T).radius at h
    rw [dist_comm, cornerDisk_dist_incircle] at h
    linarith only [h, d.radius_pos]

/-- All second-step maximizers, including ties between different vertices. -/
public theorem second_step_maximal_iff (T : Triangle) (d : Disc) :
    IsStepMaximal T (fun _ : Fin 1 => initialDisk T) d ↔
      ∃ i, d = cornerDisk T i ∧ ∀ j, (cornerDisk T j).radius ≤ (cornerDisk T i).radius := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := after_actual_incircle_one_kite h.1
    have hd := radius_le_corner_of_center_in_kite i h.1
      (hi (Metric.mem_closedBall_self d.radius_pos.le))
    have he := hd.2 (le_antisymm hd.1 (h.2 _ (cornerDisk_fits T i)))
    exact ⟨i, he, fun j => he ▸ (h.2 _ (cornerDisk_fits T j))⟩
  · rintro ⟨i, rfl, hi⟩
    refine ⟨cornerDisk_fits T i, fun c hc => ?_⟩
    obtain ⟨j, hj⟩ := after_actual_incircle_one_kite hc
    have h := radius_le_corner_of_center_in_kite j hc
      (hj (Metric.mem_closedBall_self c.radius_pos.le))
    exact h.1.trans (hi j)

public theorem second_step_exists (T : Triangle) :
    ∃ d, IsStepMaximal T (fun _ : Fin 1 => initialDisk T) d := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => (cornerDisk T j).radius) Finset.univ_nonempty
  exact ⟨cornerDisk T i, (second_step_maximal_iff T _).2
    ⟨i, rfl, fun j => hi j (Finset.mem_univ j)⟩⟩

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.inradius_lt_cornerLength
#print axioms MelissenStatement.G4Kites.radius_le_corner_of_center_in_kite
#print axioms MelissenStatement.G4Kites.cornerDisk_dist_incircle
#print axioms MelissenStatement.G4Kites.cornerDisk_faceDistance_adjacent
#print axioms MelissenStatement.G4Kites.cornerDisk_fits
#print axioms MelissenStatement.G4Kites.cornerDisk_in_own_kite
#print axioms MelissenStatement.G4Kites.second_step_maximal_iff
#print axioms MelissenStatement.G4Kites.second_step_exists
