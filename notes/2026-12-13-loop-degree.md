# Two recognizable-complete witness predicates

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/54) · codex/p11-loopdegree · [proof basis](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/tree/7db990e9e16bda7034dd203bf70f7dd2301f09ef)

## Question

Given an arbitrary finite list E of fixed equations, consider two separate predicates.

- A term typable under E reaches Ω = (λx.x x)(λx.x x) in zero or more steps.
- A term typable under E reaches some point on a nonempty cycle in zero or more steps.

Neither input includes a term, a trace table or a bound. [The formal definitions](../formal/FrontierResearch/Period/TraceCycle.lean) quantify over all contexts, terms and result types. Each predicate is Σ⁰₁-complete under computable many-one reductions. This is an ordinary corollary of checked theorems.

## Proof

For membership, enumerate finite contexts, terms, types, proposed derivation trees, finite paths and, in the second case, the position at which a terminal vertex first needs to match an earlier vertex. One can enumerate all tuples by total encoded length, with finite constructor tags, unary natural indices and delimited lists. No single component is bounded across the search. Discard malformed tuples.

Use the [finite proof checker](../standalone/OneRedex/Certificates.lean) with the width check in [valid](../standalone/OneRedex/Effective.lean). It loses no witness. A total context can be restricted to the subject width by [Has.restrict](../standalone/OneRedex/Rules.lean). Check the first vertex equals the subject and each successive edge by [mem_next](../standalone/OneRedex/Depth.lean). Test last vertex equality with Ω in the first case, or equality with a strictly earlier vertex in the second. Syntactic equality uses de Bruijn indices. This permits a zero-step stem and excludes an empty cycle. No typing of a reduct is required. These finite checks recognize precisely the existential assertions.

For hardness fix a register program P recognizing any given recognizable set L. On input n, return the literal singleton E(P,n) from [Coding.fixed](../formal/FrontierResearch/Counter/Compile.lean). The output has a covered table by [in_class](../formal/FrontierResearch/Degree/Boundary.lean) and the definition of the compiler. Its safety is equivalent to nonacceptance by [Counter.safe_iff](../formal/FrontierResearch/Counter/Equivalence.lean). By finite-context equivalence and the two covered equivalences in [TraceCycle](../formal/FrontierResearch/Period/TraceCycle.lean), membership of n in L is equivalent to each witness predicate on this same output. In particular the reductions already use one equation. The description of register recognizability in terms of general algorithms is an ordinary simulation.

## Controls and limit

A zero-edge loop would incorrectly accept every identity typing in the empty theory. Ω itself has a zero-edge path to Ω and a one-edge loop in the unsafe atom example. The [growing witness](../formal/FrontierResearch/Period/Growing.lean) defeats testing for a cycle below one chosen divergent subject. It does not refute existence of another witness.

Reaching Ω implies reaching a cycle, which implies failure of safety. Completeness of either smaller set among recognizable languages does not identify it with every failure. Proving the last inclusion reversible would give a recognizable test for all failures.
