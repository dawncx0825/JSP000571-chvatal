module
/- Target adapted from FormalConjectures/ErdosProblems/701.lean.
Copyright 2025 The Formal Conjectures Authors. Apache-2.0.
The proof below works with the predicates on sets directly. -/
public import Chvatal.Extension
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Data.Fintype.Sets

@[expose] public section

namespace Erdos701
open Chvatal Cardinal
open scoped Classical

noncomputable def encode {X : Type} [Fintype X] (F : Set (Set X)) : Family X :=
  Finset.univ.filter fun x => (↑x : Set X) ∈ F

@[simp] theorem mem_encode {X : Type} [Fintype X] {F : Set (Set X)} (s : Finset X) :
    s ∈ encode F ↔ (↑s : Set X) ∈ F := by simp [encode]

theorem size_encode {X : Type} [Fintype X] (F : Set (Set X)) :
    #F = ((encode F).card : Cardinal) := by
  let e : ↥(encode F) ≃ ↥F := Fintype.finsetEquivSet.subtypeEquiv (fun s => mem_encode s)
  rw [← Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_coe]

theorem erdos_701 : ∀ {X : Type} [Nonempty X] [Fintype X],
    ∀ (F : Set (Set X)), IsLowerSet F →
      ∃ x : X, ∀ᵉ (F' ⊆ F),
        F'.Intersecting →
          (#F' ≤ #{ A : Set X | A ∈ F ∧ x ∈ A }) := by
  intro X _ _ F hF
  have hD : IsLowerSet (encode F : Set (Finset X)) := by
    intro t s hst ht
    exact (mem_encode s).mpr (hF (Finset.coe_subset.mpr hst) ((mem_encode t).mp ht))
  obtain ⟨i, hi⟩ := uniform_cut (encode F) hD
  refine ⟨i, ?_⟩
  intro A hAF hA
  obtain ⟨B, hB, hc⟩ := hi A hA
  have hs : encode A ⊆ encode F ∩ B := by
    intro x hx
    have ha := (mem_encode x).mp hx
    exact Finset.mem_inter.mpr ⟨(mem_encode x).mpr (hAF ha), hB x ha⟩
  have hp : encode {s : Set X | s ∈ F ∧ i ∈ s} = encode F ∩ pole i := by
    ext x
    simp [pole]
  rw [size_encode, size_encode, hp]
  exact_mod_cast (Finset.card_le_card hs).trans hc

end Erdos701
