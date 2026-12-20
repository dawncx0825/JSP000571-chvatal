module
/-
Statement adapted from FormalConjectures/ErdosProblems/701.lean.
Copyright 2025 The Formal Conjectures Authors. Apache-2.0.
The specification is a proposition, with no placeholder proof.
-/
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

open Cardinal

def Erdos701.Statement : Prop := ∀ {X : Type} [Nonempty X] [Fintype X],
    ∀ (F : Set (Set X)), IsLowerSet F →
      ∃ x : X, ∀ᵉ (F' ⊆ F),
        F'.Intersecting →
          (#F' ≤ #{ A : Set X | A ∈ F ∧ x ∈ A })
