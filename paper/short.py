"""An eleven-page route from the original question to the exact degree."""
from io import BytesIO

from reportlab.lib.pagesizes import A4
from reportlab.pdfgen import canvas

from layout import (AUTHOR, COMPUTATION, DAVID, LOCAL, MARKS, ORDINARY, Page, URZY,
                    ROOT, TLCA, core, lean)

SOURCES = "https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/bc167c5fb374bebf3fe50e00d261c7baae1682e3/sources/README.md"
COMPANION = "https://mhenglein.github.io/TLCA-11-intersection-type-normalization/tlca11-safety.pdf"
OUT = ROOT / "output/pdf/tlca11.pdf"
TITLES = [
    "Which equations preserve normalization?",
    "Ordinary typing detects termination",
    "Hide a computation in one redex",
    "A condition stated entirely on types",
    "The example on the problem sheet",
    "The cost of deciding safety",
    "From search to strong normalization",
    "One finite list for every input",
    "How to cover unintended typings",
    "Closing the argument",
    "Scope, sources and verification",
]


def compose():
    stream, links = BytesIO(), []
    pdf = canvas.Canvas(stream, pagesize=A4, invariant=1, pageCompression=1, lang="en")
    pdf.setCreator("TLCA 11 project / paper/build.py")
    pdf.setTitle("TLCA 11 · Which equations on intersection types preserve normalization?")
    pdf.setAuthor(AUTHOR)
    pdf.setSubject("A criterion in Curry-style system D and the complexity of safety")
    pdf.total_pages = len(TITLES)
    pdf.body_style = ("Text", 11.0, 15.5)

    def page(i, topic):
        return Page(pdf, i, topic, TITLES[i-1], links)

    p = page(1, "Main results")
    p.para(AUTHOR, lead=True, gap=12)
    p.para("Adding a type equation can give a type to a program that runs forever. Can we tell exactly when all typable programs still terminate, whatever order we reduce them in?", lead=True)
    p.heading("The question")
    p.para("The 1993 problem submitted by Paweł Urzyczyn asks for a condition on a finite set E of equations between intersection types. We call E safe if every typable term, open or closed, is strongly normalizing. Write SN for the terms whose every sequence of β-steps is finite. Steps are allowed under λ and in both children of an application.")
    p.para("The problem sheet leaves the base rules implicit. Throughout we use Curry-style system D, fixed atoms and conversion by the least congruence containing E. Page 2 gives every rule. The choice matters for comparing results.")
    p.heading("Theorem 1   /   An exact condition")
    p.math("E is safe   ⇔   every term typable with E has an ordinary D typing.", highlight=True, size=12.2)
    p.para("There is a smaller test. We need only closed normal functions F applied to the identity I. Even the result type can be fixed. A variable hides the applications of an arbitrary program until we supply I. The resulting call can finish in three steps, yet it can still run the entire hidden program. Pages 3–4 turn this into an infinite condition using only operations on types.")
    p.para("David and Nour already reported the original pair safe. Page 5 gives a checked proof and a counterexample to a simple occurrence-count test.")
    p.heading("Theorem 2   /   The separate decision problem")
    p.math("The set of codes of safe finite equation lists is Π⁰₂-complete.", highlight=True)
    p.para("One finite list can require a search to succeed on every natural number. Each input comes from a different term, while the equations stay fixed. Conversely, every typing certificate must admit an ordinary certificate for that same term. Hence neither safety nor failure can be recognized in general.")
    p.para("Pages 6–10 give the reduction. Page 11 locates the detailed lemmas in the technical companion. The links below each page point to the Lean proofs or the cited work.")
    p.finish([("Question", [("Original sheet", TLCA), ("Fixed rules", LOCAL+"research/problem.md"), ("Companion", COMPANION), ("Sources", SOURCES)]),
              ("Lean", [("Term inclusion", lean("Complete","safe_iff_no_new_terms")), ("Type criterion", lean("Identity","tlca11")), ("Completeness", lean("Total/Completeness","pi_two_complete"))])])

    p = page(2, "Theorem 1   /   calculus")
    p.para("Write Γ ⊢ₑ M : A for a judgment. Write ⊢ without the subscript for the ordinary system, where the list of equations is empty.")
    p.math("M, N  ::=  x   |   λx.M   |   M N             A, B  ::=  a   |   A → B   |   A ∩ B")
    p.para("A context assigns a type to each free variable. We may reuse declarations and add unused ones. Variables have their assigned type. Abstracting x : A over a body of type B gives A → B. Apply a function of type A → B to an argument of type A to obtain B. Two typings of the same term in the same context give their intersection. Either component can be projected.")
    p.para("Conversion changes only the result type along equality. Take reflexivity, symmetry, transitivity and congruence in both arguments of → and ∩, starting from the listed pairs. Atoms in those pairs are fixed. There is no rule for substitution into equations, arrow decomposition, subtyping or a universal type. Repetitions and order do not matter.")
    p.heading("Lemma   /   Ordinary D types exactly the strongly normalizing terms")
    p.para("For soundness, a candidate is a set of strongly normalizing terms closed under reduction and renaming. It contains each non-abstraction all of whose immediate reducts it contains, in particular every variable. Use all strongly normalizing terms for atoms and set intersection for ∩. Interpret arrows by")
    p.math("X ⇒ Y = { f ∈ SN  |  (ρ f) u ∈ Y for every renaming ρ and every u ∈ X }.")
    p.para("This is a candidate. For closure at a non-abstraction f, inspect steps of (ρ f) u. Steps in f use the hypothesis, steps in u use induction on its reductions. There is no root step. Induction on typing permits simultaneous substitution of candidate members. For a λ, the body with a fresh variable terminates. For each argument, the root reduct belongs by induction. Steps in the body or argument are handled by induction on their reductions and closure in the result candidate. Substitute variables to conclude.")
    p.para("Conversely induct on reduction height, breaking ties by size. At a variable head, type the arguments and assign the head the corresponding arrow chain. At a λ, type the body. At a head redex with trailing arguments type its contractum with the arguments, and separately type the redex argument. Reverse the step by collecting the types demanded at its substituted occurrences. Give the binder their intersection, using the separate typing even if erased. Induction through the derivation rebuilds each use by projection. Merge contexts pointwise by ∩ throughout.")
    p.heading("Proof of the first equivalence")
    p.para("Apply the lemma to every subject typable with E. Only the subject must agree. The ordinary context and result type may both change.")
    p.finish([("Rules", [("Assignment", core("Rules","Has")), ("Equality", core("Rules","Equal")), ("Finite contexts", core("Rules","finite_iff")), ("Candidates", lean("Candidates","Candidate"))]),
              ("Proof", [("Substitution", lean("Sound","Has.fundamental")), ("Inverse", lean("Contexts","Has.inverse")), ("Ordinary D", lean("Complete","ordinary_iff")), ("Related result, Cor. 4.1", ORDINARY)])])

    p = page(3, "Theorem 1   /   one call")
    p.para("Fix an atom o. Put A = o → o, I = λx.x and W = λu.I. If E is unsafe, there is a closed normal F such that F I has type A, can reach I in three steps, and also has an infinite reduction.", lead=True)
    p.heading("Proof   /   Delay every application")
    p.para("Start with any typable M. Abstract its free variables to obtain N. Any infinite reduction persists under these abstractions. Since W discards N, the application W N has type A. Choose a fresh z, renaming bound variables as needed.")
    p.math("G(x) = x             G(λx.P) = λx.G(P)             G(P Q) = z G(P) G(Q)",
           "B = G(N)                 F = λz.z W B                 B′ = B[I/z]", highlight=True)
    p.para("Every application in G has variable head. Thus F is closed and normal. The sole initial redex of F I opens two possibilities.")
    p.math("F I   →   I W B′   →   W B′   →   I",
           "F I   →   I W B′   →*   W N   →   · · ·   inside N")
    p.para("On the second path, contract only the identities inserted by G, working from inside out. Structural induction recovers W N. So strong normalization of the call implies that of M.")
    p.heading("Typing the hidden term")
    p.para("At every application rule in the derivation for W N, record S → S where S is the arrow type of the function premise. Give z the intersection D of this finite list, using A → A for an empty list. At each application project the required component to pass the function through z. Both premises of ∩ introduction transform the same syntax. Weakening under λ keeps z available, and conversion uses the same equality. Hence F has type D → A. Ordinary D gives I every component of D and therefore D itself.")
    p.heading("Example and sharpness")
    p.para("With o = o → o, the term δ = λx.x x has type o by conversion. Take M = δ δ. It contracts to itself. Here H = λx.z x x and B = z H H. The first path returns I while the other recovers the loop inside W (δ δ).")
    p.para("Two steps could never suffice for a divergent call. After substituting I into a normal body, every redex is I V. Contracting one preserves every competitor, whether disjoint, nested inside V or enclosing it. If one more step reaches normal form, there was no competing redex. All paths finish.")
    p.finish([("Lean", [("Closure", core("Guard","close_term")), ("Hiding", core("Guard","guarded")), ("Recovery", core("Guard","single_reduces")), ("Construction", core("Guard","make_probe"))]),
              ("Checks", [("Three steps", core("","finite_three_iff")), ("Lower bound", core("Optimal","two_steps_force_strong")), ("Sharp example", core("","sharp_example"))])])

    p = page(4, "Theorem 1   /   type tables")
    p.para("We now eliminate the term quantifier from the test. The family of finite constructions below is fixed once and for all. Its size is unbounded.", lead=True)
    p.heading("Tables and operations")
    p.para("A table maps each context g to a set of types. Index variables from zero, newest first. Write a :: g for adding a declaration. Write cl for closure under forming intersections, projecting either side and converting along the chosen congruence. Define")
    p.math("Pᵢ(g) = cl { g(i) }", "L(X)(g) = cl { a → b  |  b ∈ X(a :: g) }",
           "(X · Y)(g) = cl { b  |  ∃ a,  a → b ∈ X(g) and a ∈ Y(g) }")
    p.para("At arity k a head is Pᵢ for i < k or a head times a full table at k. A full table is a head or L applied to a full table at arity k + 1. Build finite trees by these rules. Read a full tree of arity zero at the empty context twice. Write X for its value using E and Y for its ordinary value. Let J be the ordinary value of L(P₀).")
    p.heading("The criterion")
    p.math("For each such tree,   D → A ∈ X   implies   ∃ c d,  c → d ∈ Y and c ∈ J.",
           "Here A = o → o and D is any nonempty finite meet of (a → b) → (a → b).", highlight=True, size=11.6)
    p.para("For example, the tree L(L(P₀)) gives A → A on the ordinary side and (A → A) → A on the E side. The premise holds with D = A → A. The ordinary match takes c = d = A, since A belongs to J.")
    p.heading("Proof of necessity and sufficiency")
    p.para("Heads describe precisely variables with normal arguments. Full trees at arity zero describe precisely closed β-normal forms. This follows by induction, with product for application and L for abstraction. Stripping the final intersections, projections and conversions from a typing gives the generating rule. The closure restores exactly those final rules. Thus X and Y list the typings of the very same normal F, and J those of I.")
    p.para("If E is safe, a premise gives F I type A because I has type D. The call terminates strongly and so has an ordinary typing by page 2. Exposing its application rule gives the match. Conversely, for any typable M build F on page 3. Its tree satisfies the premise. A match types F I in ordinary D, so M terminates strongly.")
    p.para("The two evaluations must use the same tree. With E empty, pair the example above with λz.z δ δ on the right. The latter is normal but its call on I reaches δ δ, so it has no ordinary match.")
    p.finish([("Lean", [("Operations", lean("Tables","table_app")), ("Grammar", lean("Basis","Basis")), ("Realization", lean("Basis","Basis.realize")), ("Match", lean("Basis","accepts_iff"))]),
              ("Checks", [("Exact condition", lean("Identity","tlca11")), ("Worked tree", lean("Witness","worked_table")), ("Cost of one match", lean("Scope","individual_test"))])])

    p = page(5, "Application   /   the printed pair")
    p.para("The original sheet singles out two equations. David and Nour already reported strong normalization for this example in §6, item 1. Here is a proof in the fixed calculus.", lead=True)
    p.math("a₁ = (a₂ → a₁) ∩ (a₁ → a₁)              a₂ = a₁ → a₂", highlight=True)
    p.heading("Why the extra arrow is harmless")
    p.para("Interpret the two atoms as candidates X and Y from page 2. If each equation holds as equality of sets, conversion preserves membership by congruence. The substitution argument therefore proves safety. Omit the extra conjunct for a moment and consider")
    p.math("Φ(X,Y) = (Y ⇒ X, X ⇒ Y).")
    p.para("Order pairs by increasing first component and decreasing second component. An arrow reverses inclusion in the argument. Thus Φ is monotone in this order. Candidates form a complete lattice under inclusion. Nonempty meets are intersections, the empty meet is SN, and a join is the intersection of its upper bounds.")
    p.para("Take m to be the meet of all pairs q satisfying Φ(q) ≤ q. For each such q we have Φ(m) ≤ Φ(q) ≤ q, so Φ(m) ≤ m. Monotonicity gives Φ(Φ(m)) ≤ Φ(m). That puts Φ(m) among the pairs defining m, and gives m ≤ Φ(m). Thus m is the least fixed point.")
    p.para("Write m = (X,Y). Swapping the components gives another fixed point. Leastness now gives X ⊆ Y. Since X = Y ⇒ X, each member of X accepts every member of Y, hence also every member of X. This restores the omitted conjunct.")
    p.math("X = (Y ⇒ X) ∩ (X ⇒ X)                    Y = X ⇒ Y", highlight=True)
    p.heading("Why occurrence counts are too weak")
    p.para("An arrow reverses signs in its domain and preserves them in its codomain. Meets preserve signs in both components. Even equal counts of each sign for each atom on the two sides can admit a loop. Consider this single equation.")
    p.math("a ∩ (a → (b → b))  =  (a ∩ (a → b)) → b")
    p.para("Give x the type a ∩ (a → b). Projection types x x at b. Hence δ = λx.x x has the type on the right. Convert to the left and project. One copy of δ can take the other as its argument. The application has type b → b and reduces to itself.")
    p.finish([("Source", [("Problem sheet", TLCA), ("David and Nour, §6", DAVID), ("Model soundness", lean("Sound","Models.safe"))]),
              ("Checks", [("Printed example", lean("Example","printed_safe")), ("Signed systems", lean("Signed","signed_safe")), ("Counterexample", lean("Balanced","balanced_unsafe"))])])

    p = page(6, "Theorem 2   /   upper bound")
    p.para("An infinite criterion leaves a separate question. Could some other algorithm decide safety from E? We show exactly how hard that question is.", lead=True)
    p.heading("The language")
    p.para("Encode finite lists by natural numbers. Let Safe be the set of codes of safe lists. Malformed codes lie outside Safe. The pairing L(a,b) = (a+b)² + a + 1 is injective. Integer square root after subtracting one recovers the sum, hence both values. The projections are total and primitive recursive. We call a set P of numbers Π⁰₂ if some primitive recursive zero test b satisfies")
    p.math("p ∈ P    ⇔    ∀ n ∃ k,   b(L(p,n), k) = 0.", highlight=True)
    p.para("Theorem 2 states that Safe is in this class and that, for every such P, a primitive recursive function f prints genuine lists with p ∈ P exactly when f(p) ∈ Safe. One f works for all p. In Lean the test reads k in register 0 and L(p,n) in register 1. The printer reads p in register 0. All other registers start at zero.")
    p.heading("Membership by two finite proofs")
    p.para("Let List(e,s) check a proof that e is a list. Let Type(e,m,d) check a derivation that the term coded by m has some type in some context, with equations coded by e. The empty list has code 0. Check")
    p.math("∀ m,d  ∃ s,h     List(e,s)  ∧  ( Type(e,m,d)  ⇒  Type(0,m,h) ).", highlight=True)
    p.para("For any m,d the first conjunct forces valid input. On a valid input the implication is precisely the inclusion on page 1. If d fails, choose any h. If d succeeds, the required h may use a different context and result. Pair each block of variables to get the two quantifiers.")
    p.para("Certificates include the proof of each conversion. A command gives a conclusion and at most two premises. A bounded loop replaces the next pending goal by the checked premises. It accepts only after clearing the stack. Induction reads back a derivation, and traversing a derivation supplies such a stream and bound. All tests are primitive recursive. The companion gives the exact coding and malformed cases on page 45.")
    p.heading("A family to follow through the reduction")
    p.para("Ask for k = n and p ≠ n + 1. Parameter 0 passes every n, with unbounded witnesses. Parameter 3 passes 0 and 1, then fails only at 2. More generally p = d + 2 passes 0 through d and fails at d + 1. The reduction must expose a single missing witness while ruling out every other cause of divergence in the positive case.")
    p.finish([("Upper", [("List syntax", lean("Numerical/Read","list_iff")), ("Proof check", lean("Numerical/Horn","exact_check")), ("Bound", lean("Numerical/Upper","upper")), ("Invalid code", lean("Numerical/Controls","examples"))]),
              ("Examples", [("Test", lean("Total/Examples","trial_iff")), ("No bound", lean("Total/Examples","unbounded")), ("Parameters 0, 1, 3", lean("Total/Examples","examples"))])])

    p = page(7, "Theorem 2   /   computation")
    p.para("Fix b. Use the Church terms Z = λf x.x, U = λn f x.f (n f x), N(0) = Z and N(i+1) = U N(i). We need a closed M with")
    p.math("M N(p) N(n) ∈ SN    ⇔    ∃ k,  b(L(p,n), k) = 0.", highlight=True)
    p.heading("Delaying the recursive call")
    p.para("Represent the test on two inputs by a Church program B(x,y). A representative of i iterates its step i times in any indexed family stable under reversing head contractions with strongly normalizing arguments. Zero and successor have this property by direct application. Composition substitutes representatives. For iteration carry the current index and value in a pair. Induction on the primitive program gives B and a program Q for pairing. The companion gives these inductions on pages 30–31 and 34.")
    p.para("Let Y = λu v.u. Then B(x,y) (λu.Z) Y reaches Y at zero and Z otherwise by such head steps. Take the indexed family to require reaching the correct Boolean. For successive indices the constant step discards a normalizing argument. Put")
    p.math("F = λs x y.B(x,y) (λu.Z) Y (λr.I) (λr.r r x (U y)) s",
           "Search = λx.F F x Z                  M = λp n.Search (Q p n)", highlight=True)
    p.para("For normalizing s and representatives x,y of the two inputs, a round F s x y reaches I on success and s s x (U y) otherwise. The unchosen continuation normalizes even on failure. Its recursive body has variable head r and normalizing arguments. The actual s is supplied only after selection.")
    p.para("Reversing these steps preserves strong normalization. For a head redex with trailing arguments, assume the whole contractum and the redex argument normalize. Reductions inside the body, argument or trailing terms cannot continue forever, and any later head contraction leads to a reduct of the original contractum. See companion p. 34. First take s to be a variable and both inputs Z. Either endpoint normalizes, proving F itself normalizes as a subterm. Now take s = F. A witness permits reversal of finitely many rounds from I. With no witness, each failed round takes at least one step to the next.")
    p.heading("Translation to two combinators")
    p.para("Translate closed terms to trees of S = λf g x.f x (g x) and K = λx y.x by bracket abstraction. Translate an application componentwise. Abstract x by S K K at x, by K at each other leaf and by S on a pair of abstractions at an application. The translation reduces to the original. Conversely it preserves ordinary typings by induction, hence strong normalization by page 2. The two directions are proved on companion p. 28.")
    p.finish([("Search", [("Representation", lean("SNDiag/Primitive","represent")), ("Rounds", lean("SNDiag/Accept","search_at")), ("Two inputs", lean("Total/Simulation","binary_test"))]),
              ("Compiler", [("Syntax", lean("Bracket/Language","compile")), ("Reduction", lean("Bracket/Reduction","compile_steps")), ("Exactness", lean("Bracket/Typing","preserves_application"))])])

    p = page(8, "Theorem 2   /   construction")
    p.para("Write Z₀, U₀ and t for the translated trees of Z, U and M N(p). Thus V₀ = Z₀ and Vₙ₊₁ = U₀ Vₙ give the translations of all N(n). Only t depends on p.", lead=True)
    p.heading("The printer")
    p.para("Write A ≤ B as shorthand for the single ground equation A = A ∩ B. A term of type A can then receive type B by conversion and projection. Number the nodes of the three trees consecutively in preorder from 1. At node j give the subtree its own type atom qⱼ = 16j+15. At an application of subtrees f and u print qᶠ ≤ qᵘ → qⱼ, where superscripts indicate their root atoms.")
    p.para("For a leaf print the meet of two copies of the corresponding type below, on the left of ≤, with qⱼ on the right. Use atoms 16j+1, 16j+3, 16j+5, 16j+7 for a,b,c,d in one copy and the respective next atoms in the other. This is a finite pair of fixed types.")
    p.math("S   (a → b → c) → (d → b) → (a ∩ d) → c             K   a → b → a")
    p.para("Let R,Y,T be the root atoms of Z₀,U₀,t. Reserve X = atom 15 and o = atom 0. For C take the meet of two copies of (a → b) → (b → c) → a → c, using triples (1,3,5) and (2,4,6). Prepend just these three equations.")
    p.math("T ≤ X                      C ≤ Y → X → X                      X ≤ R → o", highlight=True)
    p.para("The printer is primitive recursive. The variable subtree for N(p) consists of p applications with fixed left tree U₀, ending at Z₀. Each layer advances the index by 1 + size(U₀). Build its list backwards in p iterations, then append the fixed parts in their specified order. Pairing and bounded list operations suffice. See companion pp. 34 and 36.")
    p.heading("A missing witness forces unsafety")
    p.para("The two leaf types follow by lookup and projection. Pair them, convert and project to get the node type. Each application equation then types the parent from its children. Put B = λu f x.f (u x). It has type C. Put F₀ = t and Fₙ₊₁ = B U₀ Fₙ. The three equations successively put F₀ at X, keep each Fₙ at X, and give Fₙ Z₀ type o. For the example p = 3 take n = 2.")
    p.math("F₂ Z₀   →*   F₁ (U₀ Z₀)   →*   t (U₀ (U₀ Z₀))")
    p.para("In general Fₙ Z₀ reduces to t Vₙ. By pages 6–7 this call diverges whenever the nth search fails. Hence safety implies success for every n.")
    p.finish([("Printer", [("Node types", lean("Cube/Tree","Tree.code")), ("Header", lean("Total/Syntax","header")), ("Coding", lean("Total/Encode","encode"))]),
              ("Calls", [("Typing", lean("Total/Calls","tower_fun")), ("Reduction", lean("Total/Calls","iter_steps")), ("Necessity", lean("Total/Calls","calls"))])])

    p = page(9, "Theorem 2   /   sufficiency")
    p.para("Suppose every t Vₙ strongly normalizes. We must cover every typable term, including ones unrelated to the calls on page 8. The key is to keep all ordinary types of each subtree at once.", lead=True)
    p.heading("Requests at an atom")
    p.para("Paint a type by replacing all atoms by o. Assign each node atom the painted ordinary types of its subtree, called its requests. Give Dₙ = atom 16n+14 all such requests for Vₙ. Give X exactly the requests Dₙ → o. All these sets are inhabited by page 2, since subterms of strongly normalizing terms strongly normalize. Only the interpretation uses infinite sets.")
    p.para("Write A ⊑ B for semantic refinement, defined below. It respects arrow variance, meets and distribution of a common arrow domain over meets of results. Every type refines o. A request atom i refines each of its requests. The essential converse is collection, for a nonempty request set and any finite prefix Δ of argument types.")
    p.math("If H ⊑ Δ → A for every request A of i,   then H ⊑ Δ → i.", highlight=True)
    p.heading("Why it works   /   companion pp. 39–42")
    p.para("A row is an infinite bit sequence. A column of types depends on a finite prefix. For a column F require strong normalization and, for each exposed arrow G → H, require every renamed copy of the term to carry members at G to members at H. Expose one column of choices by projecting outer meets, optionally opening one request for an arrow. Within each block, the adjacent odd and even atoms used for parameters form marked pairs. A choice may follow a pair of marked atoms according to the next bit on an entire prefix region. It then tests the type scheduled for that pair at that depth.")
    p.para("These tests define candidates by recursion. Assign levels 0 to o, 1 to node and numeral atoms, 2 to X and 3 to marked atoms. Take maxima through constructors. Requests and scheduled replacements lower the level of their source atom. Literal arrow children lower arrow height. The maximum pair (level, height) in lexicographic order over the rows strictly decreases for either child.")
    p.para("Refinement means that replacing A by B throughout any finite-prefix region, with arbitrary surroundings, preserves membership. For collection, split the region so the chosen requests are constant on each piece. Apply the hypotheses piece by piece. With no prefix Δ, a target test at i uses only finitely many arrows, so choose one supplying request per piece. Under a prefix, keep the same argument and vary the result. An outside mark test cannot cross a region of literal arrows. Induction on Δ restores the result.")
    p.finish([("Model", [("Requests", lean("Fan/Alphabet","demands")), ("Tests", lean("Fan/Profiles","View")), ("Descent", lean("Fan/Rank","View.down")), ("Candidates", lean("Fan/Rank","holds_iff"))]),
              ("Laws", [("Refinement", lean("Fan/Shift","Shift")), ("Read", lean("Fan/Requests","Leq.request")), ("Restore", lean("Fan/Requests","restore")), ("Collect", lean("Fan/Requests","Leq.collect"))])])

    p = page(10, "Theorem 2   /   all typings")
    p.heading("Why two copies work")
    p.para("Schedule every tuple of four types of level below 3 at arbitrarily late depths for the four pairs in each block. On a region fixed by the earlier bits, project the printed meet according to the next bit. A parameter now follows its marked pair. It can be exchanged with its scheduled type in either direction. Any competing mark test meeting that region must use the same depth. Otherwise flipping the later bit preserves both prefixes and contradicts the prescribed choice. This also forces one consistent pair for the meet in S. The full argument with surrounding entries is on companion p. 42.")
    p.heading("Application and leaves")
    p.para("If f,u have request atoms P,Q then P ⊑ Q → A for every painted result A of f u. Induct on its ordinary typing. At application read the two premises and use arrow variance. Intersections use distribution, projections use covariance and ordinary equality is literal. Collect under Q for the result atom. This validates every application equation.")
    p.para("For S and K specialize the two copies at the painted types used by ordinary introductions. For S in a body f x (g x), use the declared type of x for both a and d, the type of g x for b and the result for c. Last projections and intersections are handled under the common arrow prefix. Collect the results at the leaf. See companion pp. 23–24 and 42–43.")
    p.heading("The header and arbitrary terms")
    p.para("The call t Vₙ has an ordinary typing. Its painted result refines o, hence T ⊑ Dₙ → o. Collect to obtain T ⊑ X. Since Z₀ = V₀, we have R ⊑ D₀. Thus X ⊑ R → o. For the middle equation take D = Dₙ and E′ = Dₙ₊₁. Specialization gives")
    p.math("C ⊑ (D → E′) → (E′ → o) → D → o", "Y ⊑ D → E′                  X ⊑ E′ → o", highlight=True)
    p.para("The lower line follows from U₀ Vₙ = Vₙ₊₁ and the requests of X. Contravariance and collection under Y,X give C ⊑ Y → X → X. Each printed equation now holds in both directions since A ⊑ B implies A and A ∩ B refine each other.")
    p.para("The substitution lemma of companion pp. 43–44 applies to all columns of typings of a common term. It restores final projections, intersections and conversions, then uses induction on syntax. Take a constant typing column and substitute variables. This proves safety. Thus the list has the required equivalence. Injectivity of list coding and page 6 complete the proof.")
    p.finish([("Model", [("Specialization", lean("Fan/Marks","specialize_pair")), ("Application", lean("Fan/Trees","Profile.apply")), ("Header", lean("Fan/Closure","All.shift")), ("Induction", lean("Cube/Sound","column_substitution"))]),
              ("Result", [("Safety", lean("Fan/Safety","all_safe")), ("All calls", lean("Total/Hardness","all_iff")), ("Reduction", lean("Total/Hardness","reduction")), ("Degree", lean("Total/Completeness","pi_two_complete"))])])

    p = page(11, "Reading guide")
    p.heading("What the complexity result says")
    p.para("The primitive test formulation agrees with quantifying over a decidable ternary relation. For the latter, take complementary register programs for yes and no on all encoded triples, with a total convention off range. Pair the existential input with an accepting computation of the yes program. Checking that run is primitive recursive. Conversely a primitive test and its complement compile to such programs. Lean proves this comparison. The correspondence between registers and ordinary tape computation uses the usual simulation, explained in the companion on p. 4.")
    p.para("For program p on input 0, ask whether it halts within k steps, ignoring n. For the complement ask whether it has yet to halt after n steps, ignoring k. Both tests are primitive recursive. Neither safety nor failure can therefore be recognized in general. Even for single equations a separate reduction excludes recognition of safety. Whether failure is recognizable for single equations remains open here.")
    p.heading("What to read in the technical companion")
    p.para("Pages 9–11 give the sharp call, type tables and example. Pages 21–26 develop the underlying interpretation for one tree. Pages 28–34 treat compilation, search and coding. Pages 35–38 organize the degree proof. Pages 39–45 give its remaining details, especially the simultaneous substitution argument. The earlier reductions and failed witness tests are independent ways to check its boundaries.")
    p.heading("Sources and scope")
    p.para("P. Urzyczyn submitted TLCA problem 11 from the 1993 Gentzen meeting. The sheet asks for a condition. It does not specify all typing rules. R. David and K. Nour, An arithmetical proof of the strong normalization for the λ-calculus with recursive equations on types (2009 preprint), §6(1), report the printed example. Their general recursive-type result does not give the present classification.")
    p.para("For computation see P. Urzyczyn, A simple proof of the undecidability of strong normalisation (2003), O. Bournez, Foundations of Computer Science, Theorem 8.9, and A. Marks, Computability theory, Proposition 17.4. The linked bibliography records sources, versions, differences in conventions and related formal work.")
    p.heading("Verification")
    p.para("The links identify Lean 4.33.1 declarations. For the full checks and fresh kernel replay run python3.12 scripts/check_formal.py at the repository root. AI assisted with research, proof development, writing and review. No external peer review or priority is claimed.")
    p.finish([("Sources", [("Problem", TLCA), ("David and Nour", DAVID), ("Urzyczyn", URZY), ("Bournez", COMPUTATION), ("Marks", MARKS), ("Bibliography", SOURCES)]),
              ("Lean", [("Register equivalence", lean("Total/Matrix","register_iff")), ("Register theorem", lean("Total/Completeness","register_complete")), ("Audit", LOCAL+"formal/audit.json"), ("Full proof", COMPANION+"#page=35")])])

    pdf.save()
    return stream.getvalue(), links
