module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The arithmetic of the initial three-kite decomposition in barycentric coordinates. -/

namespace MelissenStatement.G4Kites

open Set Finset

public abbrev Weights := Fin 3 → ℝ

public def SimplexWeights : Set Weights :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

public structure KiteData where
  center : Weights
  center_mem : center ∈ SimplexWeights
  center_pos : ∀ i, 0 < center i
  contact : Fin 3 → Weights
  contact_mem : ∀ j, contact j ∈ SimplexWeights
  contact_zero : ∀ j, contact j j = 0
  contact_pos : ∀ {j i}, j ≠ i → 0 < contact j i

public def mix (t : ℝ) (u v : Weights) : Weights :=
  fun i => (1 - t) * u i + t * v i

/--
The boundary arc assigned to a vertex: on either adjacent face, take the
portion on that vertex's side of the contact point.
-/
public def KiteData.arc (K : KiteData) (i : Fin 3) : Set Weights :=
  SimplexWeights ∩ ⋃ j : {j : Fin 3 // j ≠ i},
    {w | w j.val = 0 ∧ K.contact j.val i ≤ w i}

private theorem equal_of_le {u v : Weights}
    (hu : u ∈ SimplexWeights) (hv : v ∈ SimplexWeights) (h : ∀ i, u i ≤ v i) :
    u = v := by
  funext i
  refine le_antisymm (h i) ?_
  by_contra! hi
  have hlt : (∑ j, u j) < ∑ j, v j :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩
  rw [hu.2, hv.2] at hlt
  exact (lt_irrefl _ hlt)

public theorem mix_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u v : Weights}
    (hu : u ∈ SimplexWeights) (hv : v ∈ SimplexWeights) :
    mix t u v ∈ SimplexWeights := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hu.1 i))
    (mul_nonneg ht.1 (hv.1 i)), ?_⟩
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, hv.2, mul_one]
  ring

/-- Radially extend the point until at least one barycentric coordinate is zero. -/
public theorem KiteData.ray_to_boundary (K : KiteData) {w : Weights} (hw : w ∈ SimplexWeights) :
    ∃ (t : ℝ) (v : Weights), t ∈ Icc (0 : ℝ) 1 ∧ v ∈ SimplexWeights ∧
      (∃ j, v j = 0) ∧ mix t K.center v = w := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => w i / K.center i) Finset.univ_nonempty
  let a := w j / K.center j
  have ha0 : 0 ≤ a := div_nonneg (hw.1 j) (K.center_pos j).le
  have hle (i : Fin 3) : a * K.center i ≤ w i :=
    (le_div_iff₀ (K.center_pos i)).mp (hj i (Finset.mem_univ i))
  have ha1 : a ≤ 1 := by
    calc
      a = ∑ i, a * K.center i := by rw [← Finset.mul_sum, K.center_mem.2, mul_one]
      _ ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => hle i
      _ = 1 := hw.2
  by_cases ha : a = 1
  · have hwc : K.center = w := equal_of_le K.center_mem hw (fun i => by simpa [ha] using hle i)
    refine ⟨0, K.contact 0, by simp, K.contact_mem 0, ⟨0, K.contact_zero 0⟩, ?_⟩
    rw [← hwc]
    funext i
    simp [mix]
  · let t := 1 - a
    have ht : 0 < t := sub_pos.mpr (lt_of_le_of_ne ha1 ha)
    have ht1 : t ≤ 1 := sub_le_self _ ha0
    let v : Weights := fun i => (w i - a * K.center i) / t
    have hvsum : (∑ i, v i) = 1 := by
      change (∑ i, (w i - a * K.center i) / t) = 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hw.2, K.center_mem.2, mul_one]
      exact mul_inv_cancel₀ ht.ne'
    have hv : v ∈ SimplexWeights :=
      ⟨fun i => div_nonneg (sub_nonneg.mpr (hle i)) ht.le, hvsum⟩
    have hvj : v j = 0 := by
      change (w j - (w j / K.center j) * K.center j) / t = 0
      rw [div_mul_cancel₀ _ (K.center_pos j).ne', sub_self, zero_div]
    refine ⟨t, v, ⟨ht.le, ht1⟩, hv, ⟨j, hvj⟩, ?_⟩
    funext i
    change (1 - t) * K.center i + t * ((w i - a * K.center i) / t) = w i
    have ht' : 1 - t = a := by dsimp [t]; ring
    rw [ht']
    have hc : t * ((w i - a * K.center i) / t) = w i - a * K.center i := by
      rw [mul_comm, div_mul_cancel₀ _ ht.ne']
    rw [hc]
    ring

/-- Every boundary point belongs to at least one of the three labelled arcs. -/
public theorem KiteData.boundary_in_arc (K : KiteData) {v : Weights} (hv : v ∈ SimplexWeights)
    (j : Fin 3) (hj : v j = 0) : ∃ i, v ∈ K.arc i := by
  classical
  have h : ∃ i, i ≠ j ∧ K.contact j i ≤ v i := by
    by_contra! hn
    have hle (i : Fin 3) : v i ≤ K.contact j i := by
      by_cases hi : i = j
      · subst i
        simp [hj, K.contact_zero]
      · exact (hn i hi).le
    have hex : ∃ i : Fin 3, i ≠ j := by fin_cases j <;> decide
    obtain ⟨i, hi⟩ := hex
    have hl := Finset.sum_lt_sum (fun l _ => hle l) ⟨i, Finset.mem_univ _, hn i hi⟩
    rw [hv.2, (K.contact_mem j).2] at hl
    exact (lt_irrefl _ hl)
  obtain ⟨i, hi, hic⟩ := h
  exact ⟨i, hv, Set.mem_iUnion.mpr ⟨⟨j, hi.symm⟩, hj, hic⟩⟩

private theorem fin3_exhaust {i j k l : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : l = i ∨ l = j ∨ l = k := by
  simp only [Fin.ext_iff] at hij hjk hik ⊢
  omega

/-- Different labelled arcs meet only at one of the contact points. -/
public theorem KiteData.arc_meet (K : KiteData) {i k : Fin 3} (hik : i ≠ k)
    {v : Weights} (hi : v ∈ K.arc i) (hk : v ∈ K.arc k) :
    ∃ j, v = K.contact j := by
  obtain ⟨⟨j, hji⟩, hj0, hjiV⟩ := Set.mem_iUnion.mp hi.2
  obtain ⟨⟨l, hlk⟩, hl0, hlkV⟩ := Set.mem_iUnion.mp hk.2
  have hivi : 0 < v i := (K.contact_pos hji).trans_le hjiV
  have hkvi : 0 < v k := (K.contact_pos hlk).trans_le hlkV
  have hjk : j ≠ k := by
    intro he
    exact hkvi.ne' (he ▸ hj0)
  have hli : l ≠ i := by
    intro he
    exact hivi.ne' (he ▸ hl0)
  have hlj : l = j := by
    rcases fin3_exhaust hji hik hjk (l := l) with he | he | he
    · exact he
    · exact (hli he).elim
    · exact (hlk he).elim
  subst j
  have hle (n : Fin 3) : K.contact l n ≤ v n := by
    rcases fin3_exhaust hli hik hlk (l := n) with he | he | he
    · subst n
      rw [K.contact_zero, hl0]
    · exact he ▸ hjiV
    · exact he ▸ hlkV
  exact ⟨l, (equal_of_le (K.contact_mem l) hi.1 hle).symm⟩

/--
The noncentral part of a ray has a unique boundary endpoint: any zero
coordinate in the endpoint identifies the minimum centre-normalized weight.
-/
public theorem KiteData.mix_injective_boundary (K : KiteData)
    {t s : ℝ} {v w : Weights}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ SimplexWeights) (hw : w ∈ SimplexWeights)
    (hv0 : ∃ j, v j = 0) (hw0 : ∃ j, w j = 0)
    (h : mix t K.center v = mix s K.center w) :
    t = s ∧ (t = 0 ∨ v = w) := by
  obtain ⟨j, hj⟩ := hv0
  obtain ⟨k, hk⟩ := hw0
  have h1 := congrFun h j
  have h2 := congrFun h k
  simp only [mix, hj, mul_zero, add_zero] at h1
  simp only [mix, hk, mul_zero, add_zero] at h2
  have ht_s : t ≤ s := by
    by_contra! hn
    nlinarith only [h1, mul_nonneg hs.1 (hw.1 j), mul_pos (sub_pos.mpr hn) (K.center_pos j)]
  have hs_t : s ≤ t := by
    by_contra! hn
    nlinarith only [h2, mul_nonneg ht.1 (hv.1 k), mul_pos (sub_pos.mpr hn) (K.center_pos k)]
  have hts := le_antisymm ht_s hs_t
  refine ⟨hts, ?_⟩
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  · right
    funext i
    have he := congrFun h i
    rw [← hts] at he
    have hmul : t * v i = t * w i := by simpa only [mix, add_right_inj] using he
    exact mul_left_cancel₀ ht0 hmul

/-- The input domain is compact, so its continuous radial image is a closed cell. -/
public theorem KiteData.arc_compact (K : KiteData) (i : Fin 3) : IsCompact (K.arc i) := by
  have hSclosed : IsClosed SimplexWeights := by
    have he : SimplexWeights =
        (⋂ j : Fin 3, {w : Weights | 0 ≤ w j}) ∩ {w : Weights | ∑ j, w j = 1} := by
      ext w
      simp [SimplexWeights]
    rw [he]
    exact (isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hScompact : IsCompact SimplexWeights := isCompact_Icc.of_isClosed_subset hSclosed (by
    intro w hw
    refine ⟨hw.1, ?_⟩
    intro j
    have hj : w j ≤ ∑ l, w l :=
      Finset.single_le_sum (f := w) (fun l _ => hw.1 l) (Finset.mem_univ j)
    rwa [hw.2] at hj)
  exact hScompact.inter_right (isClosed_iUnion_of_finite fun j =>
    (isClosed_eq (continuous_apply j.val) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply i)))

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.KiteData.ray_to_boundary
#print axioms MelissenStatement.G4Kites.KiteData.arc_meet
#print axioms MelissenStatement.G4Kites.KiteData.mix_injective_boundary
#print axioms MelissenStatement.G4Kites.KiteData.arc_compact
