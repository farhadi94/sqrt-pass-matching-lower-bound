# Semi-Streaming Approximate Matching Requires Polynomially Many Passes

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Bibliography](paper/refs.bib) · [Lean library](Matching.lean) · [Proof guide](docs/verification.md)

Every randomized semi-streaming algorithm that finds a $(1-\varepsilon)$-approximate maximum matching in an adversarially ordered stream needs $\Omega(1/\sqrt{\varepsilon})$ passes. The best previous unconditional lower bound was $\Omega(\log(1/\varepsilon))$, and the best upper bound is $O(1/\varepsilon^2)$.

The bound already holds for bipartite graphs. It also holds if the algorithm knows the size of a maximum matching in advance, and if it only has to output a fractional matching. For a fixed number of passes $p$ and $\varepsilon\le1/(64p^2)$, the algorithm needs $n^{1+c/(\log\log n)^p}$ bits of space for some constant $c>0$. Estimating the size of a maximum matching is a different problem and is not covered.

## Check the proofs

Install [Elan](https://github.com/leanprover/elan), make `lake` available on your path and run the following from this directory. [Lean 4.35.0](lean-toolchain) and the [Mathlib revision](lakefile.toml) are pinned, and the [manifest](lake-manifest.json) locks all other dependencies.

```sh
lake exe cache get
./scripts/check-lean.sh --replay
```

The first command downloads the compiled dependencies. The second builds the library, [audits every declaration](scripts/Audit.lean) and rechecks the project modules with `leanchecker`. The audit fails if a proof file is not imported, if a local axiom or an unfinished proof is found, or if anything depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Leave out `--replay` for a faster check.

To print the main statements, the definitions they use and their axioms, run

```sh
lake env lean scripts/Statements.lean
```

## Main statements

All names are in the `Matching` namespace. The [proof guide](docs/verification.md) covers the rest of the paper.

| Paper | Lean |
| --- | --- |
| Theorem 1.1 | [`passes_integral`, `passes_fractional`](Matching/Main.lean) |
| Theorem 1.2 | [`space_integral`, `space_fractional`](Matching/Main.lean) |
| The same bounds on all simple graphs | [`passes_general`, `space_general`](Matching/Main.lean) |

The library proves more than the paper states. [`matching_pass_lower_bound`](Matching.lean) gives the explicit bound of $\lceil\frac12\sqrt{1/\varepsilon+1}\,\rceil$ passes for $\varepsilon<1/3$, every constant success probability and all sufficiently large $n$. [`space_lower_bound`](Matching/Passes.lean) also covers algorithms that report edges during the passes and receive a maximal matching in advance.

## Rebuild the paper

With [Tectonic](https://tectonic-typesetting.github.io/) installed, run

```sh
./scripts/build-paper.sh
```

The script builds the paper in a temporary directory and replaces [`paper/main.pdf`](paper/main.pdf) only if there are no warnings.
