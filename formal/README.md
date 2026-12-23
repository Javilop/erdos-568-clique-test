# Formal checks for the clique test

The main result of this Lean package is `CliqueTest.ordering`. It applies to any simple graph, a finite vertex set S and a set U of free vertices. For every nonempty T contained in S assume

    4 |T ∩ U| + 3 |T ∖ U| − 3 e(T) ≥ 1.

Lean constructs three colours and distinct natural-number positions below |S|. The colouring is proper on S. Colour zero is confined to U and allows at most three earlier neighbours. Each other colour allows one. See `CliqueTest.witness` in [Audit.lean](Audit.lean) for the conclusion expanded into its five separate conditions.

## How the proof works

[Ordering.lean](Ordering.lean) derives a tight witness when deleting a free vertex and restricting all its neighbours fails. Submodularity shows that every possible target of these witnesses has at least two neighbours outside its set of senders. The discharging argument uses fixed payments. Each free donor of degree two or three sends respectively two or one units to a single witness. A free vertex of degree d receives at most 2(d−2), so its balance before sending is at most 4−d. A vertex may finish with a negative balance. This version dispenses with processing the arrows in decreasing order. Summing proves the deletion step, then induction produces the colouring and positions.

The same file proves `ordering_of_density` and `common_neighbour`. The input is the induced edge bound 3 e(T) + 5 ≤ 4 |T| for every T of size at least three. The conclusions are the ordering with all vertices free and the absence of two common neighbours of distinct vertices. The edge count is half the degree sum. `two_edges` proves that this division is exact.

[Scales.lean](Scales.lean) proves the real inequalities of the two general schedules at ρ = 167/500 > 1/3. It proves the bipartite schedule for ρ ≥ 3869/10000 with 1−ρ−ρ²−8ρ³ positive, using that margin divided by 128 as an explicit ε. The choice 167/500 applies only to the scale inequalities. The density input in the general argument still uses the clique exponent 4/3.

The probabilistic implication from clique Ramsey growth to the edge bound, the local triangle estimate, the bipartite extremal lemma, graph restrictions and the Ramsey embedding arguments remain written proofs. This package verifies parts of the argument for the stronger clique hypotheses in the article. It does not settle the original quadratic test in Erdős problem 568.

## Reproduction

Use Lean and mathlib v4.36.0, with the versions pinned by this directory. Python 3.10 or later suffices, with no external Python dependencies.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake env python3 -B -u verify.py
```

With a prepared environment, `python3 -B -u verify.py` also works directly when the Lean executable is on PATH and LEAN_PATH includes the dependency directories. On macOS the script stops before starting a Lean process at elevated memory pressure. An ordinary `lake build` checks the Lean files alone.

The verifier rebuilds both proof modules from source in a temporary directory, checks the audit file and inspects 15 axiom reports. The only permitted entries are `propext`, `Classical.choice` and `Quot.sound`. It also requires seven altered statements to fail at their own declarations with a type mismatch. Use `--show-controls` to print those diagnostics. This tests that the unchanged proofs reject the edits. It is not a proof of the negations of the altered statements.

[small_cases.py](small_cases.py) checks all 33,867 labelled graph and free-set assignments of orders zero through five. It constructs and tests a valid order in each of 20,141 positive instances, checks 120 witnesses to failed restrictions and 120 sets of possible senders, and rejects six invalid certificates. Two more controls illustrate why positivity must be strict and must hold on all nonempty subsets.
