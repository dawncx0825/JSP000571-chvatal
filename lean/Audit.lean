module
public import Challenge
public import Solution
meta import Lean.Util.CollectAxioms

@[expose] public section

open Lean

-- The elaborated theorem must inhabit the separately compiled specification.
example : Erdos701.Statement := @Erdos701.erdos_701

#print axioms Erdos701.erdos_701
#print axioms Erdos701.uniform_cut
#print axioms Erdos701.overlap
#print axioms Chvatal.auxiliaryKernel_bessel_bound

run_cmd do
  let allow : List Name := [``propext,``Classical.choice,``Quot.sound]
  for n in [``Erdos701.erdos_701, ``Erdos701.uniform_cut, ``Erdos701.overlap,
            ``Chvatal.auxiliaryKernel_bessel_bound] do
    for a in ← collectAxioms n do
      unless a ∈ allow do throwError "unexpected axiom {a} in {n}"
