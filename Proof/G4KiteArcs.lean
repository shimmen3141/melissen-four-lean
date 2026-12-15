module

public import G4InitialKites
import all G4KiteWeights
import all G4InitialKites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial cells are exactly the two triangular pieces at each vertex. -/
namespace MelissenStatement.G4Kites

open Set

public def vertexWeight (i : Fin 3) : Weights :=
  fun k => if k = i then 1 else 0

private theorem vertexWeight_mem (i : Fin 3) : vertexWeight i ∈ SimplexWeights := by
  classical
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [vertexWeight, h]
  · simp [vertexWeight]

private theorem weight_le_one {w : Weights} (hw : w ∈ SimplexWeights) (i : Fin 3) :
    w i ≤ 1 := by
  have h := Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)
  rwa [hw.2] at h

private theorem contact_weight_lt_one (K : KiteData) {j i : Fin 3} (hji : j ≠ i) :
    K.contact j i < 1 := by
  by_contra! h
  have he : vertexWeight i = K.contact j := by
    funext k
    have hle (l : Fin 3) : vertexWeight i l ≤ K.contact j l := by
      by_cases hl : l = i
      · simpa [vertexWeight, hl] using h
      · simpa [vertexWeight, hl] using (K.contact_mem j).1 l
    refine le_antisymm (hle k) ?_
    by_contra! hk
    have hm := Finset.sum_lt_sum (fun l _ => hle l) ⟨k, Finset.mem_univ _, hk⟩
    rw [(vertexWeight_mem i).2, (K.contact_mem j).2] at hm
    exact lt_irrefl _ hm
  have hk : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
  obtain ⟨k, hki, hkj⟩ := hk
  have he' := congrFun he k
  simp [vertexWeight, hki] at he'
  exact (K.contact_pos hkj.symm).ne' he'.symm

private theorem weights_eq_of_two_coordinates {u v : Weights}
    (hu : u ∈ SimplexWeights) (hv : v ∈ SimplexWeights) {i j : Fin 3} (hij : i ≠ j)
    (hi : u i = v i) (hj : u j = v j) : u = v := by
  funext k
  by_cases hki : k = i
  · simpa [hki] using hi
  by_cases hkj : k = j
  · simpa [hkj] using hj
  have hsingle : (∑ l, (u l - v l)) = u k - v k := by
    apply Finset.sum_eq_single k
    · intro l _ hl
      have hcases : l = i ∨ l = j ∨ l = k := by
        simp only [Fin.ext_iff] at hij hki hkj ⊢
        omega
      rcases hcases with h | h | h
      · simp [h, hi]
      · simp [h, hj]
      · exact (hl h).elim
    · simp
  rw [Finset.sum_sub_distrib, hu.2, hv.2, sub_self] at hsingle
  exact sub_eq_zero.mp hsingle.symm

/-- The cutoff on an edge is exactly a segment from the chosen vertex to the contact. -/
public theorem KiteData.arc_piece (K : KiteData) {i j : Fin 3} (hji : j ≠ i) :
    {w : Weights | w ∈ SimplexWeights ∧ w j = 0 ∧ K.contact j i ≤ w i} =
      (fun t => mix t (vertexWeight i) (K.contact j)) '' Set.Icc (0 : ℝ) 1 := by
  ext w
  constructor
  · rintro ⟨hw, hj, hcut⟩
    let t := (1 - w i) / (1 - K.contact j i)
    have hden := sub_pos.mpr (contact_weight_lt_one K hji)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr (weight_le_one hw i)) hden.le,
        (div_le_iff₀ hden).2 (by linarith only [hcut])⟩
    have hm : t * (1 - K.contact j i) = 1 - w i := div_mul_cancel₀ _ hden.ne'
    refine ⟨t, ht, weights_eq_of_two_coordinates (mix_mem ht (vertexWeight_mem i) (K.contact_mem j))
      hw hji.symm ?_ ?_⟩
    · change (1 - t) * (if i = i then 1 else 0) + t * K.contact j i = w i
      simp
      nlinarith only [hm]
    · simp [mix, vertexWeight, hji, K.contact_zero j, hj]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mix_mem ht (vertexWeight_mem i) (K.contact_mem j), ?_, ?_⟩
    · simp [mix, vertexWeight, hji, K.contact_zero j]
    · change K.contact j i ≤ (1 - t) * (if i = i then 1 else 0) + t * K.contact j i
      simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (contact_weight_lt_one K hji).le)]

/-- In the actual plane, the labelled boundary arc is exactly the two side segments. -/
public theorem KiteData.point_arc_eq (K : KiteData) (T : Triangle) (i : Fin 3) :
    point T '' K.arc i = ⋃ j : {j : Fin 3 // j ≠ i},
      segment ℝ (T.vertices i) (point T (K.contact j.val)) := by
  have hvertex : point T (vertexWeight i) = T.vertices i := by
    classical
    simp [point, vertexWeight, ite_smul]
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw.2
    have hw' : w ∈ {v : Weights | v ∈ SimplexWeights ∧ v j.val = 0 ∧ K.contact j.val i ≤ v i} :=
      ⟨hw.1, hj⟩
    rw [K.arc_piece j.property] at hw'
    obtain ⟨t, ht, rfl⟩ := hw'
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [point_mix, hvertex, segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    rw [segment_eq_image_lineMap] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have hcut : mix t (vertexWeight i) (K.contact j.val) ∈
        {v : Weights | v ∈ SimplexWeights ∧ v j.val = 0 ∧ K.contact j.val i ≤ v i} := by
      rw [K.arc_piece j.property]
      exact ⟨t, ht, rfl⟩
    refine ⟨mix t (vertexWeight i) (K.contact j.val), ⟨hcut.1, Set.mem_iUnion.mpr ⟨j, hcut.2⟩⟩, ?_⟩
    rw [point_mix, hvertex]

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.KiteData.arc_piece
#print axioms MelissenStatement.G4Kites.KiteData.point_arc_eq
