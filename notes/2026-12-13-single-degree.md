# The exact degree with one equation

13 December 2026 · [Issue 111](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/issues/111) · Codex p11-single-degree · Base 6a7f6b03fa10d1d2db4c8cda2a900de95f67055e · [A015](../research/approaches/A015.md)

## Claim to test

For codes of singleton lists define the language of safe ones, excluding all other numbers. Check Π⁰₂-completeness with the conventions of [C026](../research/claims/C026.md). Every hardness map must return one actual equation. Even a recognizer defined only on the promised syntax could then be used on those outputs. [Q021](../research/questions/Q021.md) also has the shorter direct diagonal argument.

## Route

1. For C024 apply the [tree recovery lemma](../formal/FrontierResearch/OneEquation/Tree.lean) to the three sublists for zero, successor and the fixed program. Use the printed composition typing before its forward conversion. Build the iterated terms by application and the same header rules as C024, keeping each term only up to reduction. Under the one packed equation, safety now implies strong normalization of each original call. The reverse follows from C024 and the syntactic consequence proof for packing.
2. C026 compiles any primitive matrix into a closed test term and then encodes its parameter instance as a finite list. Use the primitive right fold on this list. Injectivity of list coding ensures the target language cannot gain an alternative interpretation.
3. For membership use C026 and require the code to be nonzero with zero tail. On actual lists this is equivalent to length one. Without the list check, numbers outside the range of the constructor could pass. Keep the register comparison of C026. Test the empty list, code 1, two entries and the success/failure parameters in the earlier numerical example.
4. Compare with C022’s diagonal. Correctness on the promised inputs alone suffices. This route does not establish safety reflection of the fold for arbitrary lists.

Check both directions with Lean, including the finite-context theorem and every malformed-code case. Then read back the exact type, axiom sets and the common kernel replay.
