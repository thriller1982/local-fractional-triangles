# A sharp local criterion for fractional triangle decompositions

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · Version 1.3.0 · [Zenodo series](https://doi.org/10.5281/zenodo.25650753) · 31 December 2026

[Read the paper (PDF)](local-fractional-triangles.pdf) · [LaTeX source](local-fractional-triangles.tex)

Let G be a finite simple graph and let H be any family of permitted triangles. Write k(uv) for the number of permitted triangles containing edge uv. A fractional decomposition assigns nonnegative weights to permitted triangles so that every edge receives total weight one.

**Local criterion.** A fractional decomposition exists if every edge satisfies

$$3k(uv) \ge 2\max\{\deg_G(u),\deg_G(v)\}.$$

The factor 2/3 is best possible. The proof uses a quartic penalty on weighted degrees and bounds the contribution of each edge with positive dual slack.

For an n-vertex graph with minimum degree at least (1 − d₁)n and at most d₂n forbidden triangles through each edge, the criterion gives fractional feasibility whenever **4d₁ + 3d₂ ≤ 1**. This establishes the inclusion proposed in [Delcourt, Lesgourgues and Postle, Section 5.1](https://arxiv.org/abs/2611.28360v1). With all triangles permitted it recovers the [fractional Nash–Williams theorem](https://arxiv.org/abs/2606.11178v1).

## Fractional Steiner triple systems

The fractional Steiner triple system threshold is **2/3**, settling Lee's conjecture as stated in [Zheng, Conjecture 5.1](https://arxiv.org/pdf/2411.07981#page=23) and improving the [0.73 upper bound of Delcourt, Lesgourgues and Postle](https://arxiv.org/pdf/2611.28360#page=5).

For every fixed $0 \le \varepsilon < 1$, the infimum in Zheng's Definition 1.11 equals $2/3$. For any $c>2/3$, essential minimum codegree at least $c(n-2)$ suffices for large $n$ even without a minimum degree condition on the shadow. Adding two vertices to Lee's construction gives complete shadows with minimum codegree exactly $2(n-2)/3$ and no fractional decomposition. Thus the infimum is never attained.

### Finite orders

Let $f(n)$ be the least nonnegative integer codegree on shadow edges that guarantees a fractional decomposition. Theorem 5 gives the following bounds, also valid when the shadow must be complete.

| Order | Threshold |
| --- | --- |
| $3q+1$, $q\ge 1$ | $2q$ |
| $3q+2$, $q\ge 1$ | $2q+1$ |
| $6$ | $4$ |
| $3q$, $q\ge 3$ | Either $2q-1$ or $2q$ |

The last row remains unresolved.

## Relation to the earlier paper

The [tripartite preprint](https://doi.org/10.5281/zenodo.25649775) uses circulations and partite degrees. Here we optimize over all nonnegative edge weights and use ordinary degrees. The respective degree hypotheses are different.

## Lean 4 verification

Version 1.3.0 extends [v1.2.0](https://doi.org/10.5281/zenodo.25782549) with the endpoint obstruction and [finite upper and lower bounds](Lean/Local/Sharpness.lean). See the [verification instructions](Lean/README.md). The proof of sufficiency uses a three-copy lift and symmetrization of the earlier circulation argument. The manuscript gives a direct undirected proof.

## Rebuild and provenance

Run `pdflatex local-fractional-triangles.tex` twice. The proof does not rely on a computer search.

OpenAI Codex developed the proof as presented here, drafted the manuscript and assisted with internal checks. Codex wrote the Lean proofs using the earlier ChatGPT-assisted circulation formalization. This preprint has not undergone external peer review.

© 2026 Qingyong Liu. The manuscript, Lean code, source and documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
