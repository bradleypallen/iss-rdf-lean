# Drafting the prose of a layered argument

The Lean proof below has been taken apart mechanically into hypotheses, claims and
steps, with the state before and after each step. Write the words that go with them, for
a reader who does not read Lean. What you write is a candidate: it will be checked for
completeness by a tool, reviewed against the proof, and then read by that reader.

Write JSON to `proof-collaborator/arguments/ISRDF.closure_regimes.prose.json`. A relative path here is relative to the root of the Lean project.
The file belongs in the same directory as this brief. Use exactly this shape:

```json
{
  "for_proof": "0bfc52c9081fce823a5abc21123e64d2df581597b53453c409ac36f9c12dfc8e",
  "key_idea": "one or two sentences on why the result holds",
  "statement": "the result in the reader's notation",
  "hypotheses": {"<name>": {"reader": "…", "why_needed": "…"}},
  "claims": {"<id>": {"reader": "…", "because": "…"}},
  "steps": {"<id>": {"says": "…", "reason": "…"}},
  "weak_points": {"<id>": "…"},
  "unsure": {"<id>": "what you could not work out"}
}
```

Copy `for_proof` as given. Give every hypothesis, claim and step listed below an entry.
Give `reason` only for the steps marked as closed by automation. `unsure` is optional.

## The reader

No specification is on record. Write for a mathematically literate reader who does not read Lean.

## Notation the reader uses

- `N` is written N: the name set
- `Graph.inst μ H` is written μ(H): the instance of H under μ, a map from blank nodes to terms
- `IMap N H` is written IMap(N, H): the maps sending the blank nodes of H into N
- `Lex N` is written Lex(N): the triples all of whose terms are in N
- `G.names` is written the names of G: the names (IRIs and literals) occurring in G
- `FitEnt B G H` is written G ⊨_B H: implication in all models fit for B (the contents of Definitions 10 and 11)
- `B.herbrand` is written H_B: the Herbrand model of B
- `B.frame` is written the frame of B: the good implications of H_B (Definition 14)
- `M.br t` is written B(t): the bearer of the triple t in a model M (Definition 9)
- `M.brG Γ` is written B(Γ): the bearers of Γ in a model M; in the Herbrand model B(Γ) = Γ
- `M.I` is written the good implications of M: the pairs ⟨Γ, Δ⟩ that M counts as good implications
- `M.GEnt N G H` is written ⟦G⟧ |~ ⟦H⟧ in M: implication between the contents of G and H in the model M
- `M.Fit B` is written M is fit for B: every implication of the base B holds in M (Definition 13)
- `Regime Iri Lit Bn V` is written a regime R over V: an entailment regime over the vocabulary V of IRIs (Definition 4)
- `R.base N` is written B_R: the base specified by the regime R (Definition 13)
- `R.clPos X` is written cl(X): the ⊥-free closure cl_R(X) \ {⊥}
- `R.Inconsistent X` is written X is R-inconsistent: ⊥ ∈ cl_R(X)
- `R.Entails G H` is written G R-entails H: entailment of H by G under the regime R
- `SimpleEntails X H` is written X simply entails H: some μ has μ(H) ⊆ X, with μ ranging over all terms
- `Admissible N G H V` is written N is admissible for G, H and V: Definition 12
- `Graph.mapT ρ X` is written ρ(X): the image of X under a map ρ on terms
- `FixesLV V ρ` is written ρ fixes L ∪ V: ρ(l) = l for literals, ρ(v) = v for v ∈ V
- `Graph.terms` is written terms(X): the terms occurring in X
- `νsk` is written ν_sk: the Skolemizing instance mapping of Lemma 5, sending the blank nodes of G to fresh IRIs in N
- `Term.subst ν` is written ν, extended to terms: ν applied to blank nodes, leaving IRIs and literals alone (Definition 2)

## The Lean

```lean
/-- **Theorem 2 (Closure regimes).** Implication in the models fit for `B_R` is `R`-entailment. -/
theorem closure_regimes {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    FitEnt (R.base N) G H ↔ R.Entails G H :=
  (recovery (R.base N) hA.hG hA.hH).trans (witness_characterization R hA)
```

## Definitions the statement rests on

- `ISRDF.Term`:

  ```lean
  /-- Definition 1: the elements of `I ∪ B ∪ L`. -/
  inductive Term
    | iri   (x : Iri)
    | lit   (x : Lit)
    | bnode (b : Bn)
  ```
- `ISRDF.Triple`: A triple over an arbitrary carrier; over `Term` it is a (generalized) RDF triple, over a set of objects it is a bearer `T⟨s,p,o⟩` (Definition 9).
- `ISRDF.Triple.s`: (no doc string)
- `ISRDF.Triple.p`: (no doc string)
- `ISRDF.Triple.o`: (no doc string)
- `ISRDF.Term.IsName`: A name is an IRI or a literal (Definition 1).
- `ISRDF.Term.subst`: Extension of an instance mapping `μ : B → I ∪ B ∪ L` to terms (Definition 2).
- `ISRDF.Triple.map`: (no doc string)
- `ISRDF.Triple.terms`: The set of terms occurring in a triple.
- `ISRDF.Graph`:

  ```lean
  /-- An RDF graph (Definition 2), without the finiteness requirement. -/
  abbrev Graph (Iri Lit Bn : Type) := Set (Triple (Term Iri Lit Bn))
  ```
- `ISRDF.Graph.mapT`: Pointwise application of a map on terms to a graph.
- `ISRDF.Graph.inst`: `μ(G)`, the instance of `G` under `μ` (Definition 2).
- `ISRDF.Graph.bnodes`: The blank nodes occurring in a graph.
- `ISRDF.Graph.names`: The names occurring in a graph.
- `ISRDF.Graph.terms`: All terms occurring in a graph.
- `ISRDF.SimpleEntails`: Definition 3: `G` simply entails `H` iff some subgraph of `G` is an instance of `H`.
- `ISRDF.Rule`: A rule `⟨A, c⟩`; `concl = none` is the false-concluding case `c = ⊥`.
- `ISRDF.Rule.prem`: (no doc string)
- `ISRDF.Rule.concl`: (no doc string)
- `ISRDF.FixesLV`: Maps `ρ : I ∪ B ∪ L → I ∪ B ∪ L` fixing `L ∪ V` pointwise (Definition 4(2)).
- `ISRDF.Rule.map`: (no doc string)
- `ISRDF.Regime`:

  ```lean
  /-- Definition 4: an entailment regime over `V`. -/
  structure Regime (Iri Lit Bn : Type) (V : Set Iri) where
    rules : Set (Rule Iri Lit Bn)
    /-- (1) range restriction -/
    range : ∀ r ∈ rules, ∀ c, r.concl = some c →
      ∀ x ∈ c.terms, x ∈ r.prem.terms ∨ ∃ v ∈ V, x = Term.iri v
    /-- (2) uniformity -/
    uniform : ∀ ρ, FixesLV V ρ → ∀ r ∈ rules, r.map ρ ∈ rules
  ```
- `ISRDF.Regime.rules`: (no doc string)
- `ISRDF.Cl`: The closure `cl_R(X)` as an inductive predicate on `L^RDF ∪ {⊥}`.
- `ISRDF.Regime.clPos`: `cl_R(X) \ {⊥}`.
- `ISRDF.Regime.Inconsistent`: `X` is `R`-inconsistent iff `⊥ ∈ cl_R(X)`.
- `ISRDF.Regime.Entails`:

  ```lean
  /-- `G` `R`-entails `H`. -/
  def Entails (G H : Graph Iri Lit Bn) : Prop :=
    R.Inconsistent G ∨ SimpleEntails (R.clPos G) H
  ```
- `ISRDF.ISpace`: Definition 5: the implication space `S = P(B) × P(B)` over a set of bearers.
- `ISRDF.ISpace.add`: `⟨Γ ∪ x, Δ ∪ y⟩`.
- `ISRDF.RSR`: Definition 6: range of subjunctive robustness of a set of candidate implications.
- `ISRDF.Role`: Definition 6: the implicational role generated by `H`, as the class of all generating sets with the same `RSR`.
- `ISRDF.adj`: Adjunction on generating sets (Definition 6).
- `ISRDF.adjFam`: Adjunction of a family of generating sets indexed by `x`: choose one pair per member and union coordinatewise.
- `ISRDF.powSymj`: Power-symjunction `∇X = ⊓{⊔x | ∅ ≠ x ⊆ X}` on generating sets (symjunction is union).
- `ISRDF.CEnt`: Definition 7: content entailment, given generating sets of `⊔ gᵢ⁺` and `⊔ dⱼ⁻`.
- `ISRDF.Model`: An implication-space model for RDF (Definitions 7 and 9): a set of objects, a set of good implications over bearers `T⟨s,p,o⟩`, and an interpretation of names. (We interpret all terms; only ground triples are ever sent to bearers.)
- `ISRDF.Model.Obj`: (no doc string)
- `ISRDF.Model.I`: (no doc string)
- `ISRDF.Model.interp`: (no doc string)
- `ISRDF.IMap`: Instance mappings `bnodes(H) → N` (Definition 11), as total maps.
- `ISRDF.Lex`: The lexicon over `N`: ground triples all of whose terms lie in `N` (Definition 13).
- `ISRDF.Model.br`: The bearer map `B` (Definition 9).
- `ISRDF.Model.brG`: `B(G)`.
- `ISRDF.Model.SentEnt`: Content entailment between *sets of atomic sentences* (Definition 7 with the atomic clause): `⊔ R⁺(B t)` over `Γ` against `⊔ R⁻(B t)` over `Δ`. This is the notion fitness (Definition 13) quantifies over.
- `ISRDF.Model.groundPos`: Definition 10: the generating pair of `⟦G⟧⁺` for ground `G`.
- `ISRDF.Model.groundNeg`: Definition 10: the generating pairs of `⟦G⟧⁻` for ground `G`.
- `ISRDF.Model.pos`: Definition 11: `⟦H⟧⁺ = ∇{⟦μ(H)⟧⁺ | μ}`, on generating sets.
- `ISRDF.Model.neg`: Definition 11: `⟦H⟧⁻ = ⊔{⟦μ(H)⟧⁻ | μ}`, on generating sets.
- `ISRDF.Model.GEnt`: `⟦G⟧ |∼ ⟦H⟧` in `M`, for graphs.
- `ISRDF.Base`: Definition 13: a base over `N`, with Containment on the lexicon.
- `ISRDF.Base.rel`: (no doc string)
- `ISRDF.Model.Fit`: Definition 13: `M` is fit for `B` iff every base implication holds in `M`.
- `ISRDF.Regime.base`:

  ```lean
  /-- The base `B_R` specified by a regime (Definition 13). -/
  def Regime.base (R : Regime Iri Lit Bn V) (N : Set (Term Iri Lit Bn)) : Base N where
    rel Γ Δ := R.Inconsistent Γ ∨ (Δ ∩ R.clPos Γ).Nonempty
    containment := fun Γ _ _ _ ⟨t, ht, ht'⟩ => Or.inr ⟨t, ht', R.subset_clPos Γ ht⟩
  ```
- `ISRDF.FitEnt`:

  ```lean
  /-- Implication in the set of models fit for `B` (Definition 7, last clause). -/
  def FitEnt (B : Base N) (G H : Graph Iri Lit Bn) : Prop :=
    ∀ M : Model Iri Lit Bn, M.Fit B → M.GEnt N G H
  ```
- `ISRDF.Admissible`:

  ```lean
  /-- Definition 12: `N` is admissible for `G`, `H` and a regime over `V`. -/
  structure Admissible (N : Set (Term Iri Lit Bn)) (G H : Graph Iri Lit Bn) (V : Set Iri) : Prop where
    names : ∀ x ∈ N, Term.IsName x
    hG : G.names ⊆ N
    hH : H.names ⊆ N
    hV : ∀ v ∈ V, Term.iri v ∈ N
    skolem : ∃ sk : Bn → Iri, Set.InjOn sk G.bnodes ∧ ∀ b ∈ G.bnodes,
      Term.iri (sk b) ∈ N ∧ Term.iri (sk b) ∉ G.names ∪ H.names ∪ ((fun v => Term.iri v) '' V)
  ```

## Project lemmas the proof cites

- `ISRDF.Admissible.hG` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn} {V : Set Iri}, ISRDF.Admissible N G H V → G.names ⊆ N`. (no doc string)
- `ISRDF.Admissible.hH` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn} {V : Set Iri}, ISRDF.Admissible N G H V → H.names ⊆ N`. (no doc string)
- `ISRDF.recovery` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N) {G H : ISRDF.Graph Iri Lit Bn}, G.names ⊆ N → H.names ⊆ N → (ISRDF.FitEnt B G H ↔ B.herbrand.GEnt N G H)`. **Theorem 1 (Recovery).** For graphs `G, H` whose names lie in `N`, implication in the fit models coincides with implication in the Herbrand model.
- `ISRDF.witness_characterization` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)} (R : ISRDF.Regime Iri Lit Bn V) {G H : ISRDF.Graph Iri Lit Bn}, ISRDF.Admissible N G H V → ((R.base N).herbrand.GEnt N G H ↔ R.Entails G H)`. **Lemma 7 (Witness characterization).**

## Hypotheses: write `reader` and `why_needed`

- `hA` : `ISRDF.Admissible N G H V`. the proof is a single term, so its use is not traced step by step; read it off the Lean. Facts derived from it: none. Non-triviality check: unchecked. (already written; you may leave it out)

## Claims: write `reader` and `because`

None.

## Steps: write `says`, and `reason` where marked

None: the proof is a single term.

## Weak points: write a note for the reader

None.
