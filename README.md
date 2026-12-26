# A sharp local criterion for fractional triangle decompositions

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · [Version 1.1.0](https://doi.org/10.5281/zenodo.25658002) · 26 December 2026

[Read the paper (PDF)](local-fractional-triangles.pdf) · [LaTeX source](local-fractional-triangles.tex)

Let G be a finite simple graph and let H be any family of permitted triangles. Write k(uv) for the number of permitted triangles containing edge uv. A fractional decomposition assigns nonnegative weights to permitted triangles so that every edge receives total weight one.

**Local criterion.** A fractional decomposition exists if every edge satisfies

$$3k(uv) \ge 2\max\{\deg_G(u),\deg_G(v)\}.$$

The factor 2/3 is best possible. The proof uses a quartic penalty on weighted degrees and bounds the contribution of each edge with positive dual slack.

For an n-vertex graph with minimum degree at least (1 − d₁)n and at most d₂n forbidden triangles through each edge, the criterion gives fractional feasibility whenever **4d₁ + 3d₂ ≤ 1**. This establishes the inclusion proposed in [Delcourt, Lesgourgues and Postle, Section 5.1](https://arxiv.org/abs/2611.28360v1). With all triangles permitted it recovers the [fractional Nash–Williams theorem](https://arxiv.org/abs/2606.11178v1).

## Relation to the earlier paper

The [tripartite preprint](https://doi.org/10.5281/zenodo.25649775) uses circulations and partite degrees. Here we optimize over all nonnegative edge weights and use ordinary degrees. The respective degree hypotheses are different.

## Lean 4 verification

Version 1.1.0 adds [Lean proofs](Lean/README.md) of all four results above. The [original preprint](https://doi.org/10.5281/zenodo.25650754) and its LaTeX source are unchanged. The proof of sufficiency uses a three-copy lift and symmetrization of the earlier circulation argument. The manuscript gives a direct undirected proof.

## Rebuild and provenance

Run `pdflatex local-fractional-triangles.tex` twice. The proof does not rely on a computer search.

OpenAI Codex developed the proof as presented here, drafted the manuscript and assisted with internal checks. Codex wrote the Lean proofs using the earlier ChatGPT-assisted circulation formalization. This preprint has not undergone external peer review.

© 2026 Qingyong Liu. The manuscript, Lean code, source and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
