## ISRDF.recovery

**In words.** Fix a set N of terms and a "base" B over N, that is, a relation between pairs of graphs which at least relates any two overlapping graphs built from N. For two graphs G and H whose non-blank terms all lie in N, the following are equivalent: (a) in every model that respects B, the pair "instances of G on the left, selections from instances of H on the right" belongs to the model's distinguished set of pairs; (b) the same holds in one particular model built from B itself, whose objects are the terms, whose interpretation is the identity, and whose distinguished pairs are exactly the overlapping pairs together with the pairs of graphs over N that B relates. Blank nodes are handled by substituting members of N for them, not by quantifying over the objects of a model.

The definitions, unfolded:

- *Terms, triples, graphs.* A term is an IRI, a literal or a blank node (three disjoint kinds, built from three arbitrary types `Iri`, `Lit`, `Bn`). A triple is any three terms (subject, predicate, object) with no restriction on which kind sits where. A graph is any set of triples, finite or infinite, possibly empty.
- *Names of a graph.* `G.names` is the set of terms that are not blank nodes and occur in some triple of G, in any of the three positions.
- *Lex N.* The set of all triples whose three terms all belong to N.
- *Base over N.* A relation `rel` between two graphs, with one requirement ("containment"): if Γ and Δ are both subsets of Lex N and have a triple in common, then `rel Γ Δ`. Nothing else is required of `rel`.
- *Model.* A type `Obj` of objects, a function `interp` sending every term (blank nodes included) to an object, and a set `I` of pairs (A, B) where A and B are sets of triples of objects. The image of a graph under a model is the set of object-triples obtained by applying `interp` to the three terms of each triple.
- *The condition `CEnt I P Q`*, for sets P and Q of pairs. Form `adj P Q`, the set of all pairs (a₁ ∪ b₁, a₂ ∪ b₂) with (a₁, a₂) in P and (b₁, b₂) in Q. For a set X of pairs, let RSR(X) be the set of pairs q such that adding q componentwise to every member of X gives a member of I. `CEnt I P Q` says: every set of pairs X with RSR(X) = RSR(adj P Q) is a subset of I.
- *A model fits B* when, for all graphs Γ, Δ that are subsets of Lex N with `B.rel Γ Δ`, the condition `CEnt` holds for the one-element sets {(image of Γ, ∅)} and {(∅, image of Δ)}. (The Lean builds these two one-element sets through `adjFam`; because each triple contributes exactly one forced choice, the result is the single pair stated. When Γ is empty the pair is (∅, ∅), likewise for Δ.)
- *N-assignments.* For a graph K, an N-assignment is a function μ from blank nodes to terms that sends every blank node occurring in K to a member of N; it is unconstrained on other blank nodes. The μ-instance of K replaces each blank node b in each triple by μ(b) and leaves IRIs and literals alone. The replacement is done once, not repeatedly.
- *`M.pos N G`.* The set of pairs (A, ∅) where A is the union, over some non-empty set x of N-assignments for G, of the images of the corresponding instances of G. Every non-empty set x of assignments, of any size, contributes one pair.
- *`M.neg N H`.* The set of pairs (∅, T) where T is obtained by choosing, for every N-assignment μ for H, a non-empty subset of the image of the μ-instance of H, and taking the union of the chosen subsets. Equivalently, T is contained in the union of the images of all N-instances of H and has at least one element in the image of each N-instance.
- *`M.GEnt N G H`* is `CEnt M.I (M.pos N G) (M.neg N H)`.
- *`FitEnt B G H`*: every model that fits B satisfies `GEnt N G H`.
- *`B.herbrand`*: the model with `Obj` = the terms, `interp` = the identity, and `I` = `B.frame`, which is the set of all pairs (Γ, Δ) of graphs with a triple in common, together with all pairs (Γ, Δ) where Γ and Δ are subsets of Lex N and `B.rel Γ Δ`.

**Hypotheses.**
- Every term of G that is not a blank node belongs to N (`G.names ⊆ N`).
- Every term of H that is not a blank node belongs to N (`H.names ⊆ N`).

(B being a base over N, with its containment property, is part of the data rather than a separate hypothesis.)

**Conclusion.** `FitEnt B G H` holds if and only if `B.herbrand.GEnt N G H` holds. That is: "for every model M that fits B, `CEnt M.I (M.pos N G) (M.neg N H)`" is equivalent to "`CEnt B.frame (pos N G) (neg N H)` computed in the model whose objects are the terms and whose interpretation is the identity".

**Quantifiers.** In order, all universal: the three types `Iri`, `Lit`, `Bn` (each in `Type`); the set N of terms; the base B over N; the graphs G and H. Then the two hypotheses, then the equivalence. Inside the left-hand side there is a further universal quantifier over all models M (their object type ranges over `Type`), and "M fits B" is itself universal over all pairs of graphs Γ, Δ inside Lex N. Inside `GEnt`, on either side, the quantification is universal over every non-empty set x of N-assignments for G and every admissible T for H (and, as written, over every set of pairs X with the same RSR as `adj (pos) (neg)`). The right-hand side has no quantifier over models: it is about the single model `B.herbrand`. So the statement has the shape "true in all fitting models ⇔ true in this one model", for each fixed N, B, G, H.

**Worth noticing.**

- *The Role/RSR wording collapses.* By my own reading of the definitions (not something the bundle states), `CEnt I P Q` is equivalent to the plain inclusion `adj P Q ⊆ I`. One direction: `adj P Q` is itself one of the sets X considered. The other: if `adj P Q ⊆ I` then the pair (∅, ∅) is in RSR(adj P Q), so it is in RSR(X) for each X considered, and adding (∅, ∅) to a pair leaves it unchanged, so X ⊆ I. Under this reading:
  - "M fits B" says: whenever Γ, Δ ⊆ Lex N and `B.rel Γ Δ`, the pair (image of Γ, image of Δ) is in `M.I`.
  - "`M.GEnt N G H`" says: for every non-empty set x of N-assignments for G, and every T that lies inside the union of the images of the N-instances of H and meets the image of each one, the pair (union over x of the images of the instances of G, T) is in `M.I`.
- *What the right-hand side comes to.* In `B.herbrand` the image of a graph is the graph itself. Under the two hypotheses every N-instance of G and of H is a subset of Lex N, and by containment an overlapping pair inside Lex N is already related by `rel`. So, again by my reading, the right-hand side says: for every non-empty set x of N-assignments for G and every T as above (now a set of triples of terms), `B.rel (⋃ over x of the instances of G) T`.
- *One direction looks immediate.* `B.herbrand` fits B directly from the definition of `B.frame`, so left-to-right is an instance of the universal quantifier. The content is right-to-left.
- *Blank nodes are substitutional and relative to N.* A blank node of G or H is never interpreted existentially over a model's objects. It is replaced by members of N. Models do interpret blank nodes, as fixed objects via `interp`, but that only matters for blank nodes that survive substitution.
- *N need not consist of names.* Nothing in this statement stops N from containing blank nodes. If it does, an "instance" can still contain blank nodes, and blank nodes can appear in Lex N. (A separate structure `Admissible` in the bundle has a field requiring all members of N to be non-blank, but it is not a hypothesis here.)
- *G and H are treated asymmetrically.* For G the left component is a union of whole instances over any non-empty collection of assignments. For H the right component takes at least one triple from every instance, and may take a proper part of each.
- *Boundary cases.*
  - H empty: there is no non-empty subset of an empty instance, so `neg N H` is empty and `GEnt N G H` holds in every model. Both sides of the equivalence are true for every G.
  - G empty: `pos N G` is the single pair (∅, ∅), and `GEnt` asks that (∅, T) be in `I` for every admissible T.
  - N empty and G non-empty: by the first hypothesis G then consists only of triples of blank nodes, there is no N-assignment for it, `pos N G` is empty and `GEnt` holds in every model. Both sides are true.
  - N empty and H non-empty (so H consists only of triples of blank nodes): there is no N-assignment for H, and `neg N H` is the single pair (∅, ∅), not the empty set. `GEnt N G H` then says only that every pair in `pos N G` is in `I`, which is the bundle's definition of `Incoherent N G`.
  - G and H without blank nodes: every function is an N-assignment and every instance is the graph itself, so `GEnt` says (image of G, T) is in `I` for every non-empty T inside the image of H.
- *A base is a very weak notion.* Only containment is required. `rel` need not be monotone, transitive or closed under anything, and its values on graphs that are not subsets of Lex N play no role in "fits" or in `B.frame`. The overlapping pairs in `B.frame` are not restricted to Lex N.
- *No well-formedness on graphs.* Literals may be subjects or predicates, blank nodes may be predicates, and graphs may be infinite. Terms in predicate position count towards `names` and towards the blank nodes that get substituted.
- *Universe restrictions.* `Iri`, `Lit`, `Bn` and the object type of a model all live in `Type` (the lowest universe). "Every model" on the left means every model whose objects form a type in that universe.
- *How pairs in `I` are to be read is not stated.* The bundle gives no gloss on what membership of (A, B) in `I` means. The translation above therefore speaks only of membership.
- The hypotheses are satisfiable and neither side is trivially true or false in general. For instance, with `rel` taken to be "has a triple in common" and G = {t}, H = {u} for distinct blank-node-free triples over N, the right-hand side fails, while with H = G it holds.
