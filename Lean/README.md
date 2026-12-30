# Lean verification

This directory formalizes the five results of Qingyong Liu's [preprint](../local-fractional-triangles.pdf) with Lean 4.37.0. The statement of each result appears in [Challenge.lean](Challenge.lean). Its five placeholders are confined to this independent file. [Solution.lean](Solution.lean) exports the proofs.

| Declaration in LocalTriangles | Content |
| --- | --- |
| [local_criterion](Local/Criterion.lean) | Three times the number of permitted completions is at least twice the larger endpoint degree. |
| [factor_sharp](Local/Sharpness.lean) | Every smaller factor fails on arbitrarily large graphs. |
| [density_region](Local/Density.lean) | The entire region 4d₁ + 3d₂ ≤ 1, including the boundary. |
| [fractional_nash_williams](Local/Density.lean) | All triangles permitted and minimum degree at least 3n/4. |
| [fractional_sts_threshold](Local/Sharpness.lean) | For each fixed shadow tolerance in [0,1), every constant above 2/3 suffices eventually and every constant below fails for arbitrarily large orders. |

The last statement characterizes the infimum by strict comparisons. It quantifies over all finite vertex types, with the shadow specified by permitted triples and a witness for each edge. It does not decide the endpoint. The constant value of the infimum gives the limit in the paper directly.

[Setup.lean](Local/Setup.lean) uses finite vertex types, symmetric loopless Boolean adjacency and a permutation-invariant family of permitted triples. Degrees and completion counts are real-valued sums of indicators. Decomposition weights are nonnegative, permutation invariant and zero outside the permitted family. Each edge has total weight one.

## Proof and attribution

The sufficiency proof uses a different argument from the direct undirected optimization in the paper. [Lift.lean](Local/Lift.lean) makes three copies of the vertices and allows exactly the ordered permitted triples. An ordered edge in a fixed position has one completion for each permitted third vertex. The lifted degrees agree with the original degrees. The circulation theorem supplies weights with three prescribed marginals. Averaging over all six permutations gives undirected weights. Sharpness uses Lee's three-class construction as described in the paper.

The six modules in Tripartite are unchanged from Qingyong Liu, [Fractional triangle decompositions of balanced tripartite graphs, v1.2.0](https://doi.org/10.5281/zenodo.25654564), [commit 143abee](https://github.com/thriller1982/fractional-tripartite-triangles/tree/143abeeaf404d648f5042873fc60a5ff00c09ccd/Lean/Tripartite). Lift adapts that project's Model module. Codex wrote the new proofs using the earlier ChatGPT-assisted development. The project and reused modules are licensed under [CC BY 4.0](../LICENSE). External dependencies retain their own licenses.

## Reproduction

Run from this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Audit.lean
lake comparator --paranoid --config comparator.json
```

The final command requires a Linux environment with bubblewrap. [GitHub Actions](../.github/workflows/verify.yml) compares the definitions and statements, builds the project and checks the five axiom lists. The full Palomar preflight runs after these checks on the proof and v1.2.0 release branches or by manual dispatch. It does not submit the project to the registry.
