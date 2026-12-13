# Guide to the Lean proofs

This guide follows the numbering of the [paper](../paper/main.pdf). Import [`Matching`](../Matching.lean) to use the results. Most names below are in the `Matching` namespace or one of its sub-namespaces.

## Main results

| Paper | Lean |
| --- | --- |
| [Theorem 1.1](../paper/main.tex#L113) | [`passes_integral`](../Matching/Main.lean#L99), [`passes_fractional`](../Matching/Main.lean#L106) |
| [Theorem 1.2](../paper/main.tex#L123) | [`space_integral`](../Matching/Main.lean#L80), [`space_fractional`](../Matching/Main.lean#L89) |
| The same bounds on all simple graphs | [`passes_general`](../Matching/Main.lean#L123), [`space_general`](../Matching/Main.lean#L114) |

The library proves sharper bounds and derives these statements from them. [`matching_pass_lower_bound`](../Matching.lean#L42) gives $\lceil\frac12\sqrt{1/\varepsilon+1}\,\rceil$ passes for $\varepsilon<1/3$, and [`matching_space_lower_bound`](../Matching.lean#L28) gives the space bound for every $\varepsilon<1/(4p^2-1)$. Both hold for every constant success probability and all sufficiently large $n$. The versions for fractional output are [`fractional_pass_lower_bound`](../Matching/Fractional.lean#L251), [`fractional_space_lower_bound`](../Matching/Fractional.lean#L241).

## How to read the statements

- **Sizes.** `N` is the number of vertices. The bounds hold for all sufficiently large `N`, while the paper proves them for infinitely many. For Theorems 1.1 and 1.2, the algorithm only has to work on bipartite graphs with `N / 2` vertices on each side and a perfect matching.
- **Accuracy.** Theorem 1.1 is stated in Lean for $\varepsilon<1/3$ and gives more than $1/(8\sqrt\varepsilon)$ passes. In the space bound, the constant $c$ depends only on $p$, as in the paper.
- **Logarithms.** Lean uses natural logarithms and the paper uses base 2. The constant $c$ absorbs the difference.
- **Streams.** [`GeneralLegal`](../Matching/General.lean#L22) describes a list of distinct edges, each with its smaller endpoint first. [`OnlineMachine`](../Matching/Online.lean#L26) reads the same list in every pass and sees the pass number and the position for free. Space $s$ means at most $2^s$ states.
- **Randomness.** A random tape with an arbitrary probability distribution selects the program. [`tape_to_online`](../Matching/Tape.lean#L119) replaces it by a finite mixture.
- **Outputs.** Edges of an integral matching may be reported at any time without being counted as memory. A fractional matching is a function of the final state. [`IsFractional`](../Matching/Fractional.lean#L22) states its constraints, with arbitrary real weights.
- **What is given for free.** [`GeneralAlgorithm`](../Matching/General.lean#L39) receives the size of a maximum matching. [`TapeAlgorithm`](../Matching/Tape.lean#L22) receives a maximal matching of the graph.

As a check of the definitions, [`exact_one_pass`](../Matching/FullGraph.lean#L75) shows that a one-pass algorithm with $N^2$ bits finds a maximum matching.

## The proof

Lean formalizes a version of the proof with better constants. The structure is the same, and the table lists the corresponding steps.

| Paper | Lean |
| --- | --- |
| [Fact 3.1](../paper/main.tex#L397) | [`swap_preserves`](../Matching/Schedule.lean#L161), [`root_silent`](../Matching/Schedule.lean#L154). Replacing one player's input between two runs with the same board keeps the board unchanged. |
| [Lemma 4.1](../paper/main.tex#L448) | [`lookup_bound`](../Matching/Lookup.lean#L231). The single step is [`step`](../Matching/Comm.lean#L84), and the prediction argument is [`recovery`](../Matching/Comm.lean#L133). |
| [Lemma 5.1](../paper/main.tex#L618) | Scores and bands: [`score_shift`](../Matching/PortsGeometry.lean#L89), [`endpoint_band`](../Matching/PortsGeometry.lean#L170). Injectivity: [`endpoint_inj`](../Matching/PortsGeometry.lean#L161). Wrong indices: [`wrong_row`](../Matching/PortsGeometry.lean#L178). |
| [Lemma 5.2](../paper/main.tex#L667) | [`packing`](../Matching/PortsPacking.lean#L102) |
| [Lemma 6.1](../paper/main.tex#L729) | [`step_packed`](../Matching/GraphPacking.lean#L120), [`step_extracts`](../Matching/GraphDecoder.lean#L141); the last level is [`bottom_packed`](../Matching/GraphBottom.lean#L31), [`bottom_extracts`](../Matching/GraphBottom.lean#L39) |
| [Lemma 6.2](../paper/main.tex#L781) | [`Valid.perfect`](../Matching/GraphPublic.lean#L95), [`Valid.claim_correct`](../Matching/GraphClosed.lean#L136), [`Valid.claim_card`](../Matching/GraphClosed.lean#L143) |
| [Lemma 7.1](../paper/main.tex#L808) | [`side_count`](../Matching/Instance.lean#L50), [`ratio_one`](../Matching/Sizes.lean#L55), [`choose_guard`](../Matching/Sizes.lean#L84) |
| Section 7.2, dimensions | [`exists_dimensions`](../Matching/Dimensions.lean#L62), [`rate_dominates`](../Matching/DimensionsRate.lean#L46) |
| Section 7.3, simulation | [`finite_bound`](../Matching/Simulation.lean#L112), [`machine_space_bound`](../Matching/LowerBound.lean#L65) |
| Section 7.3, fractional output | [`IsFractional.round`](../Matching/Fractional.lean#L31), [`fractional_to_tape`](../Matching/Fractional.lean#L203) |

## Where Lean differs from the paper

- **Constants.** In the paper every level uses $8p$ bands. In Lean the number of bands is twice the number of remaining levels, and the last level is treated separately. This gives the explicit constant $\frac12$ in the number of passes.
- **Hidden values.** The paper hides bits. Lean hides elements of $\mathbb Z/q$, which allows every constant success probability.
- **Every size.** Lean takes disjoint copies of the graph and adds a few edges to reach every large `N` ([`bundles`](../Matching/Instance.lean#L139), [`add_perfect`](../Matching/GraphPad.lean#L114)).
- **Communication.** Lean proves the bound for one level by resampling and exponential moments ([`table_moment`](../Matching/CommTable.lean#L33)) instead of entropy and Pinsker's inequality.
- **Decoding.** Lean does not follow augmenting paths. It chooses one copy of every split vertex and charges each edge of the output to a vertex of this cut or to a decoded value ([`Valid.claim_card`](../Matching/GraphClosed.lean#L143)).
- **Fractional matchings.** Lean derives the integral matching in the support from Hall's theorem.
- **Stream order.** The edges that do not depend on the input come last in each pass.
