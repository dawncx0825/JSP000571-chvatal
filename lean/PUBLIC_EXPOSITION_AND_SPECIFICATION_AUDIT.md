# Statement and proof correspondence

The [exposition](../paper/main.pdf) follows the Lean proof. The exact public type is in [Solution.lean](Solution.lean). [Challenge.lean](Challenge.lean) freezes it as a proposition, so the challenge introduces no unproved theorem. The statement follows [Formal Conjectures 701](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/701.lean) without problem-database metadata.

| Mathematical step | Lean declaration |
| --- | --- |
| Complete an intersecting family using coordinate i | [anchored_extension](Chvatal/Extension.lean) |
| Count ordered pairs in each direction | [pairs_bound and pair_sum](Chvatal/Matching.lean) |
| Remove the constant coefficient and normalize total mass | [centered_dc and centered_mass](Chvatal/Matching.lean) |
| Lower bound the squared kernel by a dimension count | [auxiliaryKernel_bessel_bound](Chvatal/Kernel.lean) with t = 1/2 |
| Bound the complement overlap by a single coordinate slice | [overlap](Chvatal/Matching.lean) |
| Select a uniform coordinate before introducing the subfamily | [uniform_cut](Chvatal/Extension.lean) |
| Pass along the equivalence of finite subsets and sets | [size_encode and erdos_701](Solution.lean) |

The domain is a nonempty finite type, even when the hereditary family is empty. Intersection is required for every pair of members, including a member paired with itself. The proof of the public statement uses the original predicates on sets. The statement contains no maximality, nonempty-family or fixed-size hypotheses.

[Audit.lean](Audit.lean) checks the independent specification by type ascription and rejects any collected axiom outside the three-item allowlist. The comparator JSON records module names and policy for reference. The challenge is proposition-valued, so the executable statement check is performed by Lean in Audit, without a duplicate theorem skeleton or an external comparator run.

## Source boundaries

The kernel estimate is the midpoint specialization of the interior bound of Chang, Liu and Liu, [Section 3](https://arxiv.org/abs/2609.19123). The modules Fourier, Bessel, Auxiliary and Kernel are adapted from [boonsuan/chvatal at c19ed3aa](https://github.com/boonsuan/chvatal/tree/c19ed3aa/Chvatal), with upstream notices retained. Module declarations, imports and a deprecated rewriting lemma were updated. Unused tails of Fourier and Auxiliary were omitted. Family supplies the small compatibility interface for the kernel. The [MIT notice](../LICENSE) applies to those sources. The problem statement is adapted under [Apache-2.0](../LICENSE-APACHE) from The Formal Conjectures Authors.

Matching, Extension and the public proof implement the direct pair-counting argument. They do not import the original main theorem, spectral optimization, influence comparison, counting reduction or maximal-family extension.
