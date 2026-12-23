# A four-thirds clique test for Ramsey size linearity

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](formal) · [Integer and rational checks](checks/test.py) · [Public runs](https://github.com/Javilop/erdos-568-clique-test/actions)

Javi Lopez · 23 December 2026

[Erdős #568](https://www.erdosproblems.com/568) asks whether two tests, one on trees and one on complete graphs, guarantee that a graph has a linear Ramsey bound against every target when cost is measured in edges.

## The result

Fix a graph $G$. For every graph $H$ with $m\ge 1$ edges and no isolated vertices we prove $R(G,H)=O_G(m)$ under either of the following hypotheses.

- $R(G,K_t)\le t^{4/3+o(1)}$.
- $G$ is bipartite and $R(G,K_t)=O(t^{1+\rho})$ for some positive $\rho$ below the positive root of $1-\rho-\rho^2-8\rho^3=0$. This includes exponent 1.3869.

This is a partial result. The question allows a quadratic bound. The tree test holds for every fixed graph.

## Where the improvement comes from

[Davis’s degree-scale argument](https://github.com/1337isnot1337/solved-conjectures/blob/ce148face2f09101d76c927307d9c69121647505/research/erdos-568-ramsey-size-linear/nested.md) gives an exponent of 5/4 with an explicit subpower factor. We get a better starting set by counting triangles.

1. The clique test forces a bound on the number of edges in each induced subgraph of $G$. This gives a vertex order with two different limits on the number of earlier neighbours (Lemmas 1 and 2).
2. In a $G$-free graph on $n$ vertices of maximum degree $d$, the order lets us bound the number of triangles by $O_G(nd^{9/5})$. The proof counts edges in common neighbourhoods, then bounds the accumulated cost of a sequence of deletions (Lemma 3).
3. There is now a large sparse set or a neighbourhood with few internal edges. In the second case we first embed the high-degree vertices of the target inside that neighbourhood. Sections 4 and 5 give the scales for both cases.
4. For bipartite $G$, Section 6 starts from the extremal bound of Alon, Krivelevich and Sudakov and computes the resulting threshold.

## Verification

The full argument is in the [nine-page paper](paper.pdf). Lean covers the assigned ordering lemma, the consequences of the induced density hypothesis, and the inequalities for the scales. In particular, the triangle bound and the passage to the Ramsey conclusion use written proofs. See the [formal guide](formal/README.md) for precise statements.

| Check | What to inspect |
| --- | --- |
| [Lean declarations](formal/Audit.lean) | The order, the density assumptions and the exact inequalities |
| [Source and axiom checks](formal/verify.py) | 15 reports and seven deliberately altered statements |
| [Small graphs](formal/small_cases.py) | All 33,867 graph and free-set assignments of orders zero through five |
| [Triangle counting](checks/test.py) | The two seed identities and the Cauchy bound on all 33,868 labelled graphs of orders zero through six, plus exact scale checks |
| [Workflow](.github/workflows/check.yml) | Rebuild, fresh kernel replay, negative controls and document checks |

To reproduce the checks, run the following in a fresh checkout with Python 3.10 or later, Lean 4.36.0, Git and Poppler. The document script accepts Tectonic or pdfLaTeX. On macOS use `shasum -a 256 -c SHA256SUMS` in place of `sha256sum`.

```sh
sha256sum --check SHA256SUMS
python3 -B checks/test.py
bash checks/build.sh
cd formal
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
bash ci/check.sh
```

## Attribution and licensing

Javi Lopez used OpenAI Codex extensively in the research, proofs, review, software and writing. The paper cites the restriction argument of Davis, the encoding work of Demin and the graph results used here. Code is distributed under [MIT](LICENSE). The article, original explanatory notes and test data are distributed under [CC BY 4.0](LICENSE-DATA). External dependencies retain their own licenses.
