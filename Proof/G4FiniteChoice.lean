module

public import G4FourthStep
public import Bridge
import all G4Comparison
import all G4FourthStep
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A label is a vertex and a rank. Equal weights do not merge labels. -/
namespace MelissenStatement.G4Kites

open Finset

public abbrev ChainLabel := Fin 3 × Fin 3

public def chainPrefix (m : Fin 3 → ℕ) : Finset ChainLabel :=
  Finset.univ.filter fun a => a.2.val < m a.1

public def incrementCorner (m : Fin 3 → ℕ) (k : Fin 3) : Fin 3 → ℕ :=
  fun j => m j + (if j = k then 1 else 0)

public def cornerHead (m : Fin 3 → ℕ) (k : Fin 3) (hk : m k < 3) : ChainLabel :=
  (k, ⟨m k, hk⟩)

public theorem cornerHead_fresh (m : Fin 3 → ℕ) (k : Fin 3) (hk : m k < 3) :
    cornerHead m k hk ∉ chainPrefix m := by
  simp [chainPrefix, cornerHead]

private theorem mem_chainPrefix {m : Fin 3 → ℕ} {a : ChainLabel} :
    a ∈ chainPrefix m ↔ a.2.val < m a.1 := by simp [chainPrefix]

public theorem chainPrefix_increment (m : Fin 3 → ℕ) (k : Fin 3) (hk : m k < 3) :
    chainPrefix (incrementCorner m k) = insert (cornerHead m k hk) (chainPrefix m) := by
  ext a
  rw [mem_chainPrefix, Finset.mem_insert, mem_chainPrefix]
  change a.2.val < m a.1 + (if a.1 = k then 1 else 0) ↔
    a = (k, ⟨m k, hk⟩) ∨ a.2.val < m a.1
  rw [Prod.ext_iff]
  by_cases h : a.1 = k
  · subst k
    simp only [ite_true, true_and, Fin.ext_iff]
    omega
  · simp [h]

private theorem chainPrefix_sum {A : Type*} [AddCommMonoid A]
    (m : Fin 3 → ℕ) (hm : ∀ i, m i ≤ 3) (f : Fin 3 → ℕ → A) :
    (∑ a ∈ chainPrefix m, f a.1 (a.2.val + 1)) =
      ∑ i, ∑ j ∈ Finset.Icc 1 (m i), f i j := by
  classical
  rw [Finset.sum_sigma' (Finset.univ : Finset (Fin 3)) (fun i => Finset.Icc 1 (m i)) f]
  refine Finset.sum_bij (fun (a : ChainLabel) _ => ⟨a.1, a.2.val + 1⟩) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [chainPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr
      (show 1 ≤ a.2.val + 1 ∧ a.2.val + 1 ≤ m a.1 from ⟨by omega, by omega⟩)⟩
  · intro a _ b _ h
    have hf := congrArg Sigma.fst h
    have hs := congrArg (fun q : Σ _ : Fin 3, ℕ => q.2) h
    change a.2.val + 1 = b.2.val + 1 at hs
    exact Prod.ext hf (Fin.ext (by omega))
  · intro q hq
    obtain ⟨_, h⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp h
    let a : ChainLabel := (q.1, ⟨q.2 - 1, by have := hm q.1; omega⟩)
    have hp : a.2.val < m a.1 := by
      change q.2 - 1 < m q.1
      omega
    have ha : a ∈ chainPrefix m := by simpa [chainPrefix] using hp
    have he : a.2.val + 1 = q.2 := by
      change q.2 - 1 + 1 = q.2
      omega
    refine ⟨a, ha, ?_⟩
    cases q
    simp only [a] at he ⊢
    rw [he]
  · intro a _
    rfl

public theorem chainPrefix_card (m : Fin 3 → ℕ) (hm : ∀ i, m i ≤ 3) :
    (chainPrefix m).card = ∑ i, m i := by
  simpa [Nat.card_Icc] using chainPrefix_sum m hm (fun _ _ => (1 : ℕ))

/-- A finite certificate that the labels in s have the largest weights, with multiplicity. -/
public def HasLargest {A : Type*} (w : A → ℝ) (s : Finset A) : Prop :=
  ∀ a ∈ s, ∀ b ∉ s, w b ≤ w a

public theorem largest_empty {A : Type*} (w : A → ℝ) : HasLargest w ∅ :=
  fun a ha => (Finset.notMem_empty a ha).elim

public theorem largest_insert {A : Type*} [DecidableEq A] {w : A → ℝ} {s : Finset A} {a : A}
    (hs : HasLargest w s) (ha : ∀ b ∉ s, w b ≤ w a) :
    HasLargest w (insert a s) := by
  intro x hx y hy
  have hys : y ∉ s := fun hy' => hy (Finset.mem_insert_of_mem hy')
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ha _ hys
  · exact hs _ hx _ hys

/-- Any equal-sized choice has no larger total weight. Labels, not values, are counted. -/
public theorem sum_le_of_largest {A : Type*} [DecidableEq A] {w : A → ℝ} {s b : Finset A}
    (hs : HasLargest w s) (hc : b.card = s.card) :
    ∑ a ∈ b, w a ≤ ∑ a ∈ s, w a := by
  classical
  by_cases hb : (s \ b).Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (s \ b) w hb
    have hpS := (Finset.mem_sdiff.mp hp).1
    have hcd : (b \ s).card = (s \ b).card := Finset.card_sdiff_comm hc
    have hL : ∑ a ∈ b \ s, w a ≤ ∑ _a ∈ b \ s, w p :=
      Finset.sum_le_sum (fun a ha => hs p hpS a (Finset.mem_sdiff.mp ha).2)
    have hR : ∑ _a ∈ s \ b, w p ≤ ∑ a ∈ s \ b, w a :=
      Finset.sum_le_sum hmin
    have he : ∑ _a ∈ b \ s, w p = ∑ _a ∈ s \ b, w p := by simp [hcd]
    have hs' : ∑ a ∈ b \ s, w a ≤ ∑ a ∈ s \ b, w a := hL.trans (he.trans_le hR)
    have h₁ := Finset.sum_sdiff (s₂ := b) (s₁ := b ∩ s) (f := w) Finset.inter_subset_left
    have h₂ := Finset.sum_sdiff (s₂ := s) (s₁ := b ∩ s) (f := w) Finset.inter_subset_right
    have e₁ : b \ (b ∩ s) = b \ s := by ext a; simp
    have e₂ : s \ (b ∩ s) = s \ b := by ext a; simp
    rw [e₁] at h₁
    rw [e₂] at h₂
    linarith only [hs', h₁, h₂]
  · have he : s ⊆ b := by
      intro a ha
      by_contra hn
      exact hb ⟨a, Finset.mem_sdiff.mpr ⟨ha, hn⟩⟩
    rw [Finset.eq_of_subset_of_card_le he hc.le]

/-- The normalized contribution of a labelled angular circle. -/
public noncomputable def angularWeight (T : Triangle) (a : ChainLabel) : ℝ :=
  cornerParameter T a.1 ^ (4 * (a.2.val + 1))

/-- The supplied chain sum formula, with exactly the range used by Hervay. -/
public noncomputable def normalizedChainValue (T : Triangle) (m : Fin 3 → ℕ) : ℝ :=
  1 + ∑ i, ∑ j ∈ Finset.Icc 1 (m i), cornerParameter T i ^ (4 * j)

public theorem normalizedChainValue_eq_prefix (T : Triangle) (m : Fin 3 → ℕ) (hm : ∀ i, m i ≤ 3) :
    normalizedChainValue T m = 1 + ∑ a ∈ chainPrefix m, angularWeight T a := by
  rw [normalizedChainValue]
  exact congrArg (1 + ·) (chainPrefix_sum m hm (fun i j => cornerParameter T i ^ (4 * j))).symm

private theorem head_weight_sq (T : Triangle) (m : Fin 3 → ℕ) (k : Fin 3) (hk : m k < 3) :
    (G4Comparison.nextCornerRadius (cornerParameter T k) (m k))^2 =
      angularWeight T (cornerHead m k hk) := by
  change ((cornerParameter T k ^ (m k + 1))^2)^2 = cornerParameter T k ^ (4 * (m k+1))
  rw [← pow_mul, ← pow_mul]
  congr 1
  omega

private theorem head_is_largest_unselected (T : Triangle) (m : Fin 3 → ℕ) (k : Fin 3)
    (hm : ∀ j, m j < 3)
    (hbest : ∀ j, G4Comparison.nextCornerRadius (cornerParameter T j) (m j) ≤
      G4Comparison.nextCornerRadius (cornerParameter T k) (m k)) :
    ∀ a ∉ chainPrefix m, angularWeight T a ≤ angularWeight T (cornerHead m k (hm k)) := by
  intro a ha
  have han : m a.1 ≤ a.2.val := by
    simpa [chainPrefix, not_lt] using ha
  have ht := (actual_corner_shape T).1 a.1
  calc
    angularWeight T a ≤ angularWeight T (cornerHead m a.1 (hm a.1)) := by
      change cornerParameter T a.1 ^ (4 * (a.2.val+1)) ≤
        cornerParameter T a.1 ^ (4 * (m a.1+1))
      exact pow_le_pow_of_le_one ht.1.le ht.2.le (by omega)
    _ ≤ angularWeight T (cornerHead m k (hm k)) := by
      rw [← head_weight_sq, ← head_weight_sq]
      apply (sq_le_sq₀ ?_ ?_).mpr (hbest a.1)
      · exact sq_nonneg _
      · exact sq_nonneg _

public theorem largest_prefix_increment (T : Triangle) (m : Fin 3 → ℕ) (k : Fin 3)
    (hm : ∀ j, m j < 3) (hs : HasLargest (angularWeight T) (chainPrefix m))
    (hbest : ∀ j, G4Comparison.nextCornerRadius (cornerParameter T j) (m j) ≤
      G4Comparison.nextCornerRadius (cornerParameter T k) (m k)) :
    HasLargest (angularWeight T) (chainPrefix (incrementCorner m k)) := by
  rw [chainPrefix_increment m k (hm k)]
  exact largest_insert hs (head_is_largest_unselected T m k hm hbest)

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.chainPrefix_card
#print axioms MelissenStatement.G4Kites.sum_le_of_largest
#print axioms MelissenStatement.G4Kites.normalizedChainValue_eq_prefix
#print axioms MelissenStatement.G4Kites.largest_prefix_increment
