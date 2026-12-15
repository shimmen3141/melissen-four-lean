module

public import G4CornerMaximum
import all G4KiteWeights
import all G4InitialKites
import all G4KiteArcs
import all G4Incircle
import all G4CornerMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Affine bands in each half of an actual kite. -/
namespace MelissenStatement.G4Kites

open Set Finset

public abbrev Adjacent (i : Fin 3) := {j : Fin 3 // j ≠ i}

public noncomputable def contact (T : Triangle) (j : Fin 3) : Plane :=
  (asSimplex T).touchpoint ∅ j

/-- Affine coordinates relative to the vertex, the side contact, and the incenter. -/
public noncomputable def halfPoint (T : Triangle) (i j : Fin 3) (a b : ℝ) : Plane :=
  T.vertices i + a • (contact T j - T.vertices i) +
    b • ((initialDisk T).center - T.vertices i)

public def weightBand (lo hi : ℝ) : Set (ℝ × ℝ) :=
  {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ lo ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ hi}

/-- The physical affine image of one closed band of a half-kite. -/
public noncomputable def halfBand (T : Triangle) (i j : Fin 3) (lo hi : ℝ) : Set Plane :=
  (fun v : ℝ × ℝ => halfPoint T i j v.1 v.2) '' weightBand lo hi

private theorem weightBand_closed (lo hi : ℝ) : IsClosed (weightBand lo hi) := by
  have h : Continuous (fun v : ℝ × ℝ => v.1 + v.2) := continuous_fst.add continuous_snd
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_const h).inter (isClosed_le h continuous_const)))

public theorem halfBand_closed (T : Triangle) (i j : Fin 3) (lo hi : ℝ) :
    IsClosed (halfBand T i j lo hi) := by
  apply IsCompact.isClosed
  have h : IsCompact (weightBand lo hi) := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (weightBand_closed lo hi) (show weightBand lo hi ⊆ Icc (0 : ℝ) hi ×ˢ Icc (0 : ℝ) hi from by
      intro v hv
      obtain ⟨ha, hb, _, hh⟩ := hv
      exact ⟨⟨ha, by linarith only [hb, hh]⟩, ⟨hb, by linarith only [ha, hh]⟩⟩)
  exact h.image (by unfold halfPoint; fun_prop)

public theorem halfPoint_radial (T : Triangle) (i j : Fin 3) (u t : ℝ) :
    halfPoint T i j (t * u) (1 - t) =
      AffineMap.lineMap (initialDisk T).center
        (AffineMap.lineMap (T.vertices i) (contact T j) u) t := by
  simp only [halfPoint, AffineMap.lineMap_apply_module]
  module

private theorem contact_faceDistance_self (T : Triangle) (j : Fin 3) :
    faceDistance T j (contact T j) = 0 := by
  change faceDistance T j ((asSimplex T).touchpoint ∅ j) = _
  rw [← actual_contact T j, faceDistance_at_weights T j _ ((actualData T).contact_mem j).2,
    (actualData T).contact_zero j, zero_mul]

private theorem contact_faceDistance_pos (T : Triangle) {j k : Fin 3} (h : j ≠ k) :
    0 < faceDistance T k (contact T j) := by
  change 0 < faceDistance T k ((asSimplex T).touchpoint ∅ j)
  rw [← actual_contact T j, faceDistance_at_weights T k _ ((actualData T).contact_mem j).2]
  exact mul_pos ((actualData T).contact_pos h) (height_pos T k)

private theorem faceDistance_halfPoint (T : Triangle) (i j k : Fin 3) (a b : ℝ) :
    faceDistance T k (halfPoint T i j a b) =
      (1 - a - b) * faceDistance T k (T.vertices i) +
        a * faceDistance T k (contact T j) + b * (initialDisk T).radius := by
  let f := ((asSimplex T).signedInfDist k).toAffineMap
  have hav : halfPoint T i j a b =
      (a • (contact T j -ᵥ T.vertices i) + b • ((initialDisk T).center -ᵥ T.vertices i)) +ᵥ T.vertices i := by
    change _ = a • (contact T j - T.vertices i) + b • ((initialDisk T).center - T.vertices i) + T.vertices i
    unfold halfPoint
    abel
  have hR : f (initialDisk T).center = (initialDisk T).radius :=
    (asSimplex T).signedInfDist_incenter k
  change f (halfPoint T i j a b) =
    (1 - a - b) * f (T.vertices i) + a * f (contact T j) + b * (initialDisk T).radius
  rw [hav, f.map_vadd, map_add, map_smul, map_smul, f.linearMap_vsub, f.linearMap_vsub, hR]
  simp only [smul_eq_mul, vadd_eq_add, vsub_eq_sub]
  ring

/-- The coordinate b is proportional to inward distance from the adjacent edge. -/
public theorem faceDistance_own_halfPoint (T : Triangle) {i j : Fin 3} (hj : j ≠ i) (a b : ℝ) :
    faceDistance T j (halfPoint T i j a b) = b * (initialDisk T).radius := by
  have hv : faceDistance T j (T.vertices i) = 0 :=
    (asSimplex T).signedInfDist_apply_of_ne hj.symm
  rw [faceDistance_halfPoint, hv, contact_faceDistance_self, mul_zero, mul_zero, zero_add, zero_add]

/-- In one half-kite the two affine coordinates are unique. -/
public theorem halfPoint_injective (T : Triangle) {i j : Fin 3} (hj : j ≠ i)
    {a b a' b' : ℝ} (h : halfPoint T i j a b = halfPoint T i j a' b') : a = a' ∧ b = b' := by
  have hbb := congrArg (faceDistance T j) h
  rw [faceDistance_own_halfPoint T hj, faceDistance_own_halfPoint T hj] at hbb
  have hb := mul_right_cancel₀ (initialDisk T).radius_pos.ne' hbb
  subst b'
  have ha : a • (contact T j - T.vertices i) = a' • (contact T j - T.vertices i) := by
    unfold halfPoint at h
    exact add_left_cancel (add_right_cancel h)
  refine ⟨?_, rfl⟩
  have hv : contact T j - T.vertices i ≠ 0 :=
    sub_ne_zero.mpr (touchpoint_ne_vertex T hj.symm)
  by_contra hn
  have hz : (a - a') • (contact T j - T.vertices i) = 0 := by rw [sub_smul, ha, sub_self]
  exact (smul_ne_zero (sub_ne_zero.mpr hn) hv) hz

/-- Points common to opposite halves are on the incenter–vertex axis. -/
public theorem opposite_halfPoint_eq (T : Triangle) {i j k : Fin 3}
    (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) {a b A B : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A)
    (h : halfPoint T i j a b = halfPoint T i k A B) :
    a = 0 ∧ A = 0 ∧ b = B := by
  have he (l : Fin 3) := congrArg (faceDistance T l) h
  have hj' : faceDistance T j (T.vertices i) = 0 :=
    (asSimplex T).signedInfDist_apply_of_ne hj.symm
  have hk' : faceDistance T k (T.vertices i) = 0 :=
    (asSimplex T).signedInfDist_apply_of_ne hk.symm
  have h₁ := he j
  have h₂ := he k
  rw [faceDistance_own_halfPoint T hj, faceDistance_halfPoint, hj', mul_zero, zero_add] at h₁
  rw [faceDistance_own_halfPoint T hk, faceDistance_halfPoint, hk', mul_zero, zero_add] at h₂
  have hp := contact_faceDistance_pos T hjk
  have hP := contact_faceDistance_pos T hjk.symm
  have hZ : a * faceDistance T k (contact T j) + A * faceDistance T j (contact T k) = 0 := by
    linarith only [h₁, h₂]
  have hz : a = 0 := by
    by_contra hn
    have hpos := mul_pos (lt_of_le_of_ne ha (fun h => hn h.symm)) hp
    have hnon := mul_nonneg hA hP.le
    linarith only [hZ, hpos, hnon]
  have hzz : A = 0 := by
    by_contra hn
    have hpos := mul_pos (lt_of_le_of_ne hA (fun h => hn h.symm)) hP
    have hnon := mul_nonneg ha hp.le
    linarith only [hZ, hpos, hnon]
  rw [hzz, zero_mul, zero_add] at h₁
  exact ⟨hz, hzz, mul_right_cancel₀ (initialDisk T).radius_pos.ne' h₁⟩

private theorem radial_mem_kite (T : Triangle) (i : Fin 3) (j : Adjacent i)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (initialDisk T).center (AffineMap.lineMap (T.vertices i) (contact T j.val) u) t
      ∈ (actualData T).kite T i := by
  let K := actualData T
  let w := mix u (vertexWeight i) (K.contact j.val)
  have hw : w ∈ {v : Weights | v ∈ SimplexWeights ∧ v j.val = 0 ∧ K.contact j.val i ≤ v i} := by
    rw [K.arc_piece j.property]
    exact ⟨u, hu, rfl⟩
  have hV : point T (vertexWeight i) = T.vertices i := by
    classical
    simp [point, vertexWeight, ite_smul]
  refine ⟨⟨t, w⟩, ⟨ht, hw.1, Set.mem_iUnion.mpr ⟨j, hw.2⟩⟩, ?_⟩
  change point T (mix t K.center (mix u (vertexWeight i) (K.contact j.val))) = _
  rw [point_mix, point_mix, actual_center, hV, actual_contact]
  rfl

/-- The full two affine halves give exactly the original closed kite. -/
public theorem kite_eq_halfBands (T : Triangle) (i : Fin 3) :
    (actualData T).kite T i = ⋃ j : Adjacent i, halfBand T i j.val 0 1 := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨j, u, t, hj, hu, ht, _, he⟩ := kite_point_representation T i p hp
    refine Set.mem_iUnion.mpr ⟨⟨j, hj⟩, ⟨(t * u, 1 - t), ?_, ?_⟩⟩
    · exact ⟨mul_nonneg ht.1 hu.1, sub_nonneg.mpr ht.2,
        add_nonneg (mul_nonneg ht.1 hu.1) (sub_nonneg.mpr ht.2), by
          nlinarith only [mul_le_mul_of_nonneg_left hu.2 ht.1]⟩
    · exact (halfPoint_radial T i j u t).trans he.symm
  · intro p hp
    obtain ⟨j, ⟨⟨a, b⟩, h, rfl⟩⟩ := Set.mem_iUnion.mp hp
    obtain ⟨ha, hb, _, hab⟩ := h
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change a + b ≤ 1 at hab
    have ht : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hab, ha], by linarith only [hb]⟩
    by_cases hb₁ : b = 1
    · have ha₀ : a = 0 := by linarith only [ha, hab, hb₁]
      rw [hb₁, ha₀]
      have h₀ := radial_mem_kite T i j (t := 0) (u := 0) (by simp) (by simp)
      rw [← halfPoint_radial] at h₀
      simpa only [zero_mul, sub_zero] using h₀
    · have hd : 0 < 1 - b := lt_of_le_of_ne ht.1 (by
        intro he
        exact hb₁ (by linarith only [he]))
      have hu : a / (1 - b) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ha hd.le, (div_le_one hd).2 (by linarith only [hab])⟩
      have h₀ := radial_mem_kite T i j ht hu
      rw [← halfPoint_radial, mul_div_cancel₀ _ hd.ne', sub_sub_cancel] at h₀
      exact h₀

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.halfBand_closed
#print axioms MelissenStatement.G4Kites.halfPoint_injective
#print axioms MelissenStatement.G4Kites.opposite_halfPoint_eq
#print axioms MelissenStatement.G4Kites.kite_eq_halfBands
