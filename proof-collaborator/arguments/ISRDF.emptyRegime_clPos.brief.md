# Drafting the prose of a layered argument

The Lean proof below has been taken apart mechanically into hypotheses, claims and
steps, with the state before and after each step. Write the words that go with them, for
a reader who does not read Lean. What you write is a candidate: it will be checked for
completeness by a tool, reviewed against the proof, and then read by that reader.

Write JSON to `proof-collaborator/arguments/ISRDF.emptyRegime_clPos.prose.json`. A relative path here is relative to the root of the Lean project.
The file belongs in the same directory as this brief. Use exactly this shape:

```json
{
  "for_proof": "736b56621d0ddd794fd764e5eabb9ef783eb98c77cf34ec30a16eac7eaf0d119",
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
- `M.Incoherent N G` is written ⟦G⟧ is incoherent in M: ⟦G⟧ implies the empty succedent in M
- `emptyRegime Iri Lit Bn V` is written the empty regime: the regime with no rules (R = ∅), whose entailment is simple entailment

## The Lean

```lean
theorem emptyRegime_clPos (V : Set Iri) (X : Graph Iri Lit Bn) :
    (emptyRegime Iri Lit Bn V).clPos X = X := by
  ext t
  constructor
  · intro h
    obtain ⟨t', ht', e⟩ := emptyRegime_cl h
    exact Option.some.inj e ▸ ht'
  · exact fun h => Cl.base h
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
- `ISRDF.Triple`:

  ```lean
  /-- A triple over an arbitrary carrier; over `Term` it is a (generalized) RDF triple,
  over a set of objects it is a bearer `T⟨s,p,o⟩` (Definition 9). -/
  structure Triple (α : Type) where
    s : α
    p : α
    o : α
  ```
- `ISRDF.Triple.s`: (no doc string)
- `ISRDF.Triple.p`: (no doc string)
- `ISRDF.Triple.o`: (no doc string)
- `ISRDF.Triple.map`: (no doc string)
- `ISRDF.Triple.terms`: The set of terms occurring in a triple.
- `ISRDF.Graph`:

  ```lean
  /-- An RDF graph (Definition 2), without the finiteness requirement. -/
  abbrev Graph (Iri Lit Bn : Type) := Set (Triple (Term Iri Lit Bn))
  ```
- `ISRDF.Graph.mapT`: Pointwise application of a map on terms to a graph.
- `ISRDF.Graph.terms`: All terms occurring in a graph.
- `ISRDF.Rule`:

  ```lean
  /-- A rule `⟨A, c⟩`; `concl = none` is the false-concluding case `c = ⊥`. -/
  structure Rule (Iri Lit Bn : Type) where
    prem  : Graph Iri Lit Bn
    concl : Option (Triple (Term Iri Lit Bn))
  ```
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
- `ISRDF.Cl`:

  ```lean
  /-- The closure `cl_R(X)` as an inductive predicate on `L^RDF ∪ {⊥}`. -/
  inductive Cl (R : Regime Iri Lit Bn V) (X : Graph Iri Lit Bn) :
      Option (Triple (Term Iri Lit Bn)) → Prop
    | base {t} : t ∈ X → Cl R X (some t)
    | step {r} : r ∈ R.rules → (∀ a ∈ r.prem, Cl R X (some a)) → Cl R X r.concl
  ```
- `ISRDF.Regime.clPos`:

  ```lean
  /-- `cl_R(X) \ {⊥}`. -/
  def clPos (X : Graph Iri Lit Bn) : Graph Iri Lit Bn := {t | Cl R X (some t)}
  ```
- `ISRDF.emptyRegime`:

  ```lean
  /-- The empty regime (`R = ∅`), whose entailment is simple entailment. -/
  def emptyRegime (Iri Lit Bn : Type) (V : Set Iri) : Regime Iri Lit Bn V where
    rules := ∅
    range := fun _ h => (Set.notMem_empty _ h).elim
    uniform := fun _ _ _ h => (Set.notMem_empty _ h).elim
  ```

## Project lemmas the proof cites

- `ISRDF.emptyRegime_cl` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {X : ISRDF.Graph Iri Lit Bn} {c : Option (ISRDF.Triple (ISRDF.Term Iri Lit Bn))}, ISRDF.Cl (ISRDF.emptyRegime Iri Lit Bn V) X c → ∃ t ∈ X, c = some t`. (no doc string)
- `ISRDF.Cl.base` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {R : ISRDF.Regime Iri Lit Bn V} {X : ISRDF.Graph Iri Lit Bn} {t : ISRDF.Triple (ISRDF.Term Iri Lit Bn)}, t ∈ X → ISRDF.Cl R X (some t)`. A constructor: one of the rules that define the type or predicate it belongs to.

## Hypotheses: write `reader` and `why_needed`

None.

## Claims: write `reader` and `because`

- `c1` (case, line 324): `t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X`
- `c2` (obtain, line 325, inside c1): `ht' : t' ∈ X; e : some t = some t'`
- `c3` (case, line 327): `t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X`

## Steps: write `says`, and `reason` where marked

- `s1` (line 322, main line): `ext t`
  - before: to show: (emptyRegime Iri Lit Bn V).clPos X = X
  - after: now known: t : Triple (Term Iri Lit Bn); left to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X ↔ t ∈ X
- `s2` (line 323, main line): `constructor`
  - before: to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X ↔ t ∈ X
  - after: splits into 2 goals: mp: t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X; mpr: t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X
- `s3` (line 324, in c1): `· intro h …`
  - before: to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X
  - after: this goal is finished
  - cites: ISRDF.emptyRegime_cl
- `s4` (line 324, in c1): `intro h`
  - before: to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X
  - after: now known: h : t ∈ (emptyRegime Iri Lit Bn V).clPos X; left to show: t ∈ X
- `s5` (line 325, in c2): `obtain ⟨t', ht', e⟩ := emptyRegime_cl h`
  - before: to show: t ∈ X
  - after: now known: t' : Triple (Term Iri Lit Bn); now known: ht' : t' ∈ X; now known: e : some t = some t'
  - uses: h
  - cites: ISRDF.emptyRegime_cl
- `s6` (line 326, in c1): `exact Option.some.inj e ▸ ht'`
  - before: to show: t ∈ X
  - after: this goal is finished
  - uses: e, ht'
- `s7` (line 327, in c3): `· exact fun h => Cl.base h`
  - before: to show: t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X
  - after: this goal is finished
- `s8` (line 327, in c3): `exact fun h => Cl.base h`
  - before: to show: t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X
  - after: this goal is finished

## Weak points: write a note for the reader

None.
