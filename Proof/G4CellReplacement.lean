module

public import Mathlib.Topology.Basic

/-! Replace one member of a closed cover without rebuilding its overlap proof. -/
namespace MelissenStatement.G4Kites

open Set

public abbrev ReplacementIndex {I : Type*} (old : I) (J : Type*) :=
  {k : I // k ≠ old} ⊕ J

public def replaceCell {X I J : Type*} (C : I → Set X) (old : I) (D : J → Set X) :
    ReplacementIndex old J → Set X
  | .inl k => C k.val
  | .inr j => D j

public theorem replaceCell_cover {X I J : Type*} (C : I → Set X) (old : I)
    (D : J → Set X) (hD : C old = ⋃ j, D j) :
    (⋃ k, C k) = ⋃ u : ReplacementIndex old J, replaceCell C old D u := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    by_cases h : k = old
    · subst k
      rw [hD] at hk
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hk
      exact Set.mem_iUnion.mpr ⟨.inr j, hj⟩
    · exact Set.mem_iUnion.mpr ⟨.inl ⟨k, h⟩, hk⟩
  · intro x hx
    obtain ⟨(k | j), h⟩ := Set.mem_iUnion.mp hx
    · exact Set.mem_iUnion.mpr ⟨k.val, h⟩
    · refine Set.mem_iUnion.mpr ⟨old, ?_⟩
      rw [hD]
      exact Set.mem_iUnion.mpr ⟨j, h⟩

public theorem replaceCell_closed {X I J : Type*} [TopologicalSpace X]
    (C : I → Set X) (old : I) (D : J → Set X)
    (hC : ∀ k, IsClosed (C k)) (hD : ∀ j, IsClosed (D j))
    (u : ReplacementIndex old J) : IsClosed (replaceCell C old D u) := by
  cases u with
  | inl k => exact hC k.val
  | inr j => exact hD j

/--
Old faces retain their overlap certificates. Refined faces need new certificates
only against each other; against untouched faces their containment in the parent
cell is enough. Old barriers may be enlarged by the new disk.
-/
public theorem replaceCell_overlap {X I J : Type*} (C : I → Set X) (old : I) (D : J → Set X)
    {B B' : Set X} (hB : B ⊆ B') (hD : ∀ j, D j ⊆ C old)
    (hc : Pairwise fun k l => C k ∩ C l ⊆ B)
    (hd : Pairwise fun j k => D j ∩ D k ⊆ B') :
    Pairwise fun k l : ReplacementIndex old J => replaceCell C old D k ∩ replaceCell C old D l ⊆ B' := by
  intro k l hkl x hx
  cases k with
  | inl a =>
    cases l with
    | inl b =>
      have hab : a.val ≠ b.val := fun h => hkl (congrArg Sum.inl (Subtype.ext h))
      exact hB (hc hab hx)
    | inr b => exact hB (hc a.property ⟨hx.1, hD b hx.2⟩)
  | inr a =>
    cases l with
    | inl b => exact hB (hc b.property ⟨hx.2, hD a hx.1⟩)
    | inr b => exact hd (fun h => hkl (congrArg Sum.inr h)) hx

end MelissenStatement.G4Kites

#print axioms MelissenStatement.G4Kites.replaceCell_cover
#print axioms MelissenStatement.G4Kites.replaceCell_closed
#print axioms MelissenStatement.G4Kites.replaceCell_overlap
