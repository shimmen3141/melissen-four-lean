module

public import G4KiteWeights
import all G4KiteWeights
public import G4CellCuts
import all Statement
public import Mathlib.Geometry.Euclidean.Incenter
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FunProp

/-!
# The initial three closed radial kites of an actual triangle

Different kites can intersect only on the three radial spokes. A finite
closed-cover argument avoids treating the internal diagonal from a vertex
to the incenter as a separator.
-/

namespace MelissenStatement.G4Kites

open Set Finset

public def point (T : Triangle) (w : Weights) : Plane :=
  ∑ j, w j • T.vertices j

private theorem point_eq_affine (T : Triangle) {w : Weights} (hw : w ∈ SimplexWeights) :
    point T w = Finset.univ.affineCombination ℝ T.vertices w :=
  (Finset.affineCombination_eq_linear_combination _ _ _ hw.2).symm

public theorem point_mix (T : Triangle) (t : ℝ) (u v : Weights) :
    point T (mix t u v) = AffineMap.lineMap (point T u) (point T v) t := by
  rw [AffineMap.lineMap_apply_module]
  simp only [point, mix, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private theorem point_injective (T : Triangle) {v w : Weights}
    (hv : v ∈ SimplexWeights) (hw : w ∈ SimplexWeights)
    (h : point T v = point T w) : v = w := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.vertices).1 T.nondegenerate
    v w hv.2 hw.2
  rwa [← point_eq_affine T hv, ← point_eq_affine T hw]

/-- Every point of the actual closed triangle has nonnegative barycentric weights. -/
public theorem region_eq_point_image (T : Triangle) : T.region = point T '' SimplexWeights := by
  classical
  unfold Triangle.region
  rw [convexHull_range_eq_exists_affineCombination]
  ext x
  constructor
  · rintro ⟨s, w, hnon, hsum, heq⟩
    let v := (s : Set (Fin 3)).indicator w
    have hvsum : (∑ i, v i) = 1 := by
      simpa only [v, Finset.sum_indicator_subset _ (Finset.subset_univ s)] using hsum
    have hv : v ∈ SimplexWeights := by
      refine ⟨?_, hvsum⟩
      intro i
      by_cases hi : i ∈ s
      · simpa [v, hi] using hnon i hi
      · simp [v, hi]
    refine ⟨v, hv, ?_⟩
    rw [point_eq_affine T hv]
    exact (Finset.affineCombination_indicator_subset w T.vertices
      (Finset.subset_univ s)).symm.trans heq
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Finset.univ, w, fun i _ => hw.1 i, hw.2, (point_eq_affine T hw).symm⟩

/-- The closed radial kite from the chosen centre to one labelled boundary arc. -/
public def KiteData.kite (K : KiteData) (T : Triangle) (i : Fin 3) : Set Plane :=
  (fun e : ℝ × Weights => point T (mix e.1 K.center e.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ K.arc i)

public theorem KiteData.kite_closed (K : KiteData) (T : Triangle) (i : Fin 3) :
    IsClosed (K.kite T i) := by
  apply IsCompact.isClosed
  refine ((show IsCompact (Set.Icc (0 : ℝ) 1) from isCompact_Icc).prod (K.arc_compact i)).image ?_
  unfold point mix
  fun_prop

public theorem KiteData.kite_cover (K : KiteData) (T : Triangle) :
    T.region = ⋃ i, K.kite T i := by
  rw [region_eq_point_image]
  apply Set.Subset.antisymm
  · rintro x ⟨w, hw, rfl⟩
    obtain ⟨t, v, ht, hv, ⟨j, hj⟩, heq⟩ := K.ray_to_boundary hw
    obtain ⟨i, hi⟩ := K.boundary_in_arc hv j hj
    exact Set.mem_iUnion.mpr ⟨i, ⟨⟨t, v⟩, ⟨ht, hi⟩, congrArg (point T) heq⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩ := hi
    exact ⟨mix t K.center v, mix_mem ht K.center_mem hv.1, rfl⟩

/-- Different kites meet only on the three centre-to-contact spokes. -/
public theorem KiteData.kite_meet (K : KiteData) (T : Triangle) {i j : Fin 3} (hij : i ≠ j) :
    K.kite T i ∩ K.kite T j ⊆
      ⋃ k, segment ℝ (point T K.center) (point T (K.contact k)) := by
  intro x hx
  obtain ⟨⟨t, v⟩, ⟨ht, hv⟩, hxv⟩ := hx.1
  obtain ⟨⟨s, w⟩, ⟨hs, hw⟩, hxw⟩ := hx.2
  change point T (mix t K.center v) = x at hxv
  change point T (mix s K.center w) = x at hxw
  change t ∈ Set.Icc (0 : ℝ) 1 at ht
  change s ∈ Set.Icc (0 : ℝ) 1 at hs
  change v ∈ K.arc i at hv
  change w ∈ K.arc j at hw
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv.2
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hw.2
  have heq := point_injective T (mix_mem ht K.center_mem hv.1)
    (mix_mem hs K.center_mem hw.1) (hxv.trans hxw.symm)
  rcases (K.mix_injective_boundary ht hs hv.1 hw.1 ⟨a.val, ha.1⟩ ⟨b.val, hb.1⟩ heq).2 with hzero | hsame
  · have hxcenter : x = point T K.center := by
      rw [← hxv, hzero, point_mix, AffineMap.lineMap_apply_zero]
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [hxcenter]
    exact left_mem_segment ℝ _ _
  · subst w
    obtain ⟨k, hcontact⟩ := K.arc_meet hij hv hw
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [← hxv, hcontact, segment_eq_image_lineMap]
    exact ⟨t, ht, (point_mix T t K.center (K.contact k)).symm⟩

/--
Finite closed-cover selection with overlaps blocked by the predecessor disks.
This avoids proving which polygon edges inside one glued kite are interior
diagonals: only overlaps between *different* cells matter.
-/
public theorem fitsAfter_one_closed_cell_of_overlaps {I : Type*} [Finite I]
    {T : Triangle} {n : ℕ} {prior : Fin n → Disc} {d : Disc} (hf : FitsAfter T prior d)
    (C : I → Set Plane) (hc : ∀ i, IsClosed (C i)) (hcover : T.region ⊆ ⋃ i, C i)
    (hmeet : Pairwise fun i j => C i ∩ C j ⊆
      ⋃ k, Metric.closedBall (prior k).center (prior k).radius) :
    ∃ i, Metric.closedBall d.center d.radius ⊆ C i := by
  classical
  let U (i : I) : Set Plane := interior T.region ∩ (⋃ j : {j : I // j ≠ i}, C j.val)ᶜ
  have hopen (i : I) : IsOpen (U i) :=
    isOpen_interior.inter (isClosed_iUnion_of_finite (fun j : {j : I // j ≠ i} => hc j.val)).isOpen_compl
  have hsub (i : I) : U i ⊆ C i := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover (interior_subset hx.1))
    by_cases he : j = i
    · exact he ▸ hj
    · exact (hx.2 (Set.mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)).elim
  have hd : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    exact hj.2 (Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hsub i hi⟩)
  have hint : Metric.ball d.center d.radius ⊆ interior T.region :=
    interior_maximal (Metric.ball_subset_closedBall.trans hf.1) Metric.isOpen_ball
  have hav := G4Cells.open_disk_avoids_predecessors hf
  have hcov : Metric.ball d.center d.radius ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (interior_subset (hint hx)))
    refine Set.mem_iUnion.mpr ⟨i, hint hx, ?_⟩
    intro hj
    obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hj
    exact Set.disjoint_left.mp hav hx (hmeet j.property.symm ⟨hi, hj'⟩)
  have hne : (Metric.ball d.center d.radius).Nonempty :=
    ⟨d.center, Metric.mem_ball_self d.radius_pos⟩
  obtain ⟨i, hi⟩ := G4Cells.one_open_cell U hopen hd hne Metric.isPreconnected_ball hcov
  rw [← closure_ball d.center d.radius_pos.ne']
  exact ⟨i, closure_minimal (hi.trans (hsub i)) (hc i)⟩

public def asSimplex (T : Triangle) : Affine.Triangle ℝ Plane :=
  ⟨T.vertices, T.nondegenerate⟩

/-- The actual three kite data from Mathlib's incenter and face touchpoints. -/
public noncomputable def actualData (T : Triangle) : KiteData where
  center := (asSimplex T).excenterWeights ∅
  center_mem := ⟨fun i => ((asSimplex T).excenterWeights_empty_pos i).le,
    (asSimplex T).excenterExists_empty.sum_excenterWeights_eq_one⟩
  center_pos := (asSimplex T).excenterWeights_empty_pos
  contact := (asSimplex T).touchpointWeights ∅
  contact_mem := by
    intro j
    refine ⟨fun i => ?_, (asSimplex T).sum_touchpointWeights ∅ j⟩
    by_cases h : j = i
    · subst i
      simp
    · exact ((asSimplex T).touchpointWeights_empty_pos h).le
  contact_zero := (asSimplex T).touchpointWeights_eq_zero
  contact_pos := (asSimplex T).touchpointWeights_empty_pos

/-- The positive-radius disk centred at the actual incenter. -/
public noncomputable def initialDisk (T : Triangle) : Disc :=
  ⟨(asSimplex T).incenter, (asSimplex T).inradius, (asSimplex T).inradius_pos⟩

public theorem actual_center (T : Triangle) :
    point T (actualData T).center = (initialDisk T).center := by
  rw [point_eq_affine T (actualData T).center_mem]
  exact (asSimplex T).incenter_eq_affineCombination.symm

public theorem actual_contact (T : Triangle) (j : Fin 3) :
    point T ((actualData T).contact j) = (asSimplex T).touchpoint ∅ j := by
  rw [point_eq_affine T ((actualData T).contact_mem j)]
  exact (asSimplex T).affineCombination_touchpointWeights ∅ j

/--
After the actual incircle has been placed, an arbitrary feasible candidate
lies in at least one of the three actual closed kites.
-/
public theorem after_actual_incircle_one_kite {T : Triangle} {d : Disc}
    (hf : FitsAfter T (fun _ : Fin 1 => initialDisk T) d) :
    ∃ i, Metric.closedBall d.center d.radius ⊆ (actualData T).kite T i := by
  let K := actualData T
  apply fitsAfter_one_closed_cell_of_overlaps hf (K.kite T) (K.kite_closed T)
    (K.kite_cover T).le
  intro i j hij
  apply (K.kite_meet T hij).trans
  have hcontact (k : Fin 3) : point T (K.contact k) ∈
      Metric.closedBall (initialDisk T).center (initialDisk T).radius := by
    rw [Metric.mem_closedBall, actual_contact T k, dist_comm]
    exact ((asSimplex T).dist_incenter k).le
  rw [actual_center]
  exact (G4Cells.three_spokes_covered (initialDisk T) (fun k => point T (K.contact k))
    hcontact).trans (Set.subset_iUnion (fun _ : Fin 1 =>
      Metric.closedBall (initialDisk T).center (initialDisk T).radius) 0)

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.KiteData.kite_closed
#print axioms MelissenStatement.G4Kites.KiteData.kite_cover
#print axioms MelissenStatement.G4Kites.KiteData.kite_meet
#print axioms MelissenStatement.G4Kites.fitsAfter_one_closed_cell_of_overlaps
#print axioms MelissenStatement.G4Kites.after_actual_incircle_one_kite
