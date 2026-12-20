# Drafting the prose of a layered argument

The Lean proof below has been taken apart mechanically into hypotheses, claims and
steps, with the state before and after each step. Write the words that go with them, for
a reader who does not read Lean. What you write is a candidate: it will be checked for
completeness by a tool, reviewed against the proof, and then read by that reader.

Write JSON to `proof-collaborator/arguments/ISRDF.incoherence_recovery.prose.json`. A relative path here is relative to the root of the Lean project.
The file belongs in the same directory as this brief. Use exactly this shape:

```json
{
  "for_proof": "49a71171cba8640ddb81799609f86aa34e6217a4f56b1ecffbf160e705bb4af4",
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

## The Lean

```lean
/-- **Proposition 2 (Incoherence recovery).** -/
theorem incoherence_recovery {G : Graph Iri Lit Bn} (hA : Admissible N G ∅ V) :
    (R.base N).herbrand.Incoherent N G ↔ R.Inconsistent G := by
  rw [Model.incoherent_iff]
  simp only [Base.herbrand_brG]
  constructor
  · intro h
    by_contra hcons
    obtain ⟨νsk, σ, hνsk, hσ, hσG, -⟩ := skolemization hA
    have hpair := h {νsk} (by simpa using hνsk) (Set.singleton_nonempty _)
    rw [Set.biUnion_singleton] at hpair
    have hΓlex : G.inst νsk ⊆ Lex N := Graph.inst_subset_lex hA.hG hνsk
    rcases (R.mem_frame_iff hΓlex (Set.empty_subset _)).1 hpair with hi | ⟨t, ht, -⟩
    · apply hcons
      have := R.inconsistent_map hσ hi
      rwa [hσG] at this
    · exact ht
  · intro hi x hx hne
    have hΓlex : (⋃ ν ∈ x, G.inst ν) ⊆ Lex N := by
      intro t ht
      simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨ν, hν, ht⟩ := ht
      exact Graph.inst_subset_lex hA.hG (hx hν) ht
    rw [R.mem_frame_iff hΓlex (Set.empty_subset _)]
    left
    obtain ⟨ν₀, hν₀⟩ := hne
    exact R.inconsistent_mono (Set.subset_biUnion_of_mem (u := fun ν => G.inst ν) hν₀)
      (R.inconsistent_map (fixesLV_subst V ν₀) hi)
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
- `ISRDF.Regime.Inconsistent`:

  ```lean
  /-- `X` is `R`-inconsistent iff `⊥ ∈ cl_R(X)`. -/
  def Inconsistent (X : Graph Iri Lit Bn) : Prop := Cl R X none
  ```
- `ISRDF.ISpace`: Definition 5: the implication space `S = P(B) × P(B)` over a set of bearers.
- `ISRDF.ISpace.add`: `⟨Γ ∪ x, Δ ∪ y⟩`.
- `ISRDF.RSR`: Definition 6: range of subjunctive robustness of a set of candidate implications.
- `ISRDF.Role`: Definition 6: the implicational role generated by `H`, as the class of all generating sets with the same `RSR`.
- `ISRDF.adj`: Adjunction on generating sets (Definition 6).
- `ISRDF.adjFam`: Adjunction of a family of generating sets indexed by `x`: choose one pair per member and union coordinatewise.
- `ISRDF.powSymj`: Power-symjunction `∇X = ⊓{⊔x | ∅ ≠ x ⊆ X}` on generating sets (symjunction is union).
- `ISRDF.CEnt`: Definition 7: content entailment, given generating sets of `⊔ gᵢ⁺` and `⊔ dⱼ⁻`.
- `ISRDF.IC`: Definition 8: the canonical frame.
- `ISRDF.Model`: An implication-space model for RDF (Definitions 7 and 9): a set of objects, a set of good implications over bearers `T⟨s,p,o⟩`, and an interpretation of names. (We interpret all terms; only ground triples are ever sent to bearers.)
- `ISRDF.Model.Obj`: (no doc string)
- `ISRDF.Model.I`: (no doc string)
- `ISRDF.Model.interp`: (no doc string)
- `ISRDF.IMap`: Instance mappings `bnodes(H) → N` (Definition 11), as total maps.
- `ISRDF.Lex`: The lexicon over `N`: ground triples all of whose terms lie in `N` (Definition 13).
- `ISRDF.Model.br`: The bearer map `B` (Definition 9).
- `ISRDF.Model.brG`: `B(G)`.
- `ISRDF.Model.groundPos`: Definition 10: the generating pair of `⟦G⟧⁺` for ground `G`.
- `ISRDF.Model.pos`: Definition 11: `⟦H⟧⁺ = ∇{⟦μ(H)⟧⁺ | μ}`, on generating sets.
- `ISRDF.Model.Incoherent`:

  ```lean
  /-- `⟦G⟧ |∼ ∅` in `M`: the adjunction over the empty succedent family is generated by
  `⟨∅, ∅⟩` (Proposition 2). -/
  def Incoherent (N : Set (Term Iri Lit Bn)) (G : Graph Iri Lit Bn) : Prop :=
    CEnt M.I (M.pos N G) {(∅, ∅)}
  ```
- `ISRDF.Base`: Definition 13: a base over `N`, with Containment on the lexicon.
- `ISRDF.Base.rel`: (no doc string)
- `ISRDF.Base.frame`: Definition 14: the frame induced by a base (bearers are the ground triples themselves, since the Herbrand bearer map is the identity).
- `ISRDF.Base.herbrand`:

  ```lean
  /-- Definition 15: the Herbrand model of a base. -/
  abbrev Base.herbrand (B : Base N) : Model Iri Lit Bn :=
    ⟨Term Iri Lit Bn, B.frame, fun x => x⟩
  ```
- `ISRDF.Regime.base`:

  ```lean
  /-- The base `B_R` specified by a regime (Definition 13). -/
  def Regime.base (R : Regime Iri Lit Bn V) (N : Set (Term Iri Lit Bn)) : Base N where
    rel Γ Δ := R.Inconsistent Γ ∨ (Δ ∩ R.clPos Γ).Nonempty
    containment := fun Γ _ _ _ ⟨t, ht, ht'⟩ => Or.inr ⟨t, ht', R.subset_clPos Γ ht⟩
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
- `ISRDF.Base.herbrand_brG` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N) (G : ISRDF.Graph Iri Lit Bn), B.herbrand.brG G = G`. (no doc string)
- `ISRDF.Graph.inst_subset_lex` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} {G : ISRDF.Graph Iri Lit Bn}, G.names ⊆ N → ∀ {ν : Bn → ISRDF.Term Iri Lit Bn}, ν ∈ ISRDF.IMap N G → ISRDF.Graph.inst ν G ⊆ ISRDF.Lex N`. (no doc string)
- `ISRDF.Model.incoherent_iff` : `∀ {Iri Lit Bn : Type} (M : ISRDF.Model Iri Lit Bn) {N : Set (ISRDF.Term Iri Lit Bn)} {G : ISRDF.Graph Iri Lit Bn}, M.Incoherent N G ↔ ∀ x ⊆ ISRDF.IMap N G, x.Nonempty → (⋃ ν ∈ x, M.brG (ISRDF.Graph.inst ν G), ∅) ∈ M.I`. (no doc string)
- `ISRDF.Regime.inconsistent_map` : `∀ {Iri Lit Bn : Type} {V : Set Iri} (R : ISRDF.Regime Iri Lit Bn V) {ρ : ISRDF.Term Iri Lit Bn → ISRDF.Term Iri Lit Bn}, ISRDF.FixesLV V ρ → ∀ {X : ISRDF.Graph Iri Lit Bn}, R.Inconsistent X → R.Inconsistent (ISRDF.Graph.mapT ρ X)`. (no doc string)
- `ISRDF.Regime.inconsistent_mono` : `∀ {Iri Lit Bn : Type} {V : Set Iri} (R : ISRDF.Regime Iri Lit Bn V) {X Y : ISRDF.Graph Iri Lit Bn}, X ⊆ Y → R.Inconsistent X → R.Inconsistent Y`. (no doc string)
- `ISRDF.Regime.mem_frame_iff` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)} (R : ISRDF.Regime Iri Lit Bn V) {Γ Δ : ISRDF.Graph Iri Lit Bn}, Γ ⊆ ISRDF.Lex N → Δ ⊆ ISRDF.Lex N → ((Γ, Δ) ∈ (R.base N).frame ↔ R.Inconsistent Γ ∨ Set.Nonempty (Δ ∩ R.clPos Γ))`. In the Herbrand model of `B_R`, a pair of ground graphs over `N` is a good implication iff `Γ` is `R`-inconsistent or `Δ` meets `cl_R(Γ)`.
- `ISRDF.fixesLV_subst` : `∀ {Iri Lit Bn : Type} (V : Set Iri) (μ : Bn → ISRDF.Term Iri Lit Bn), ISRDF.FixesLV V (ISRDF.Term.subst μ)`. Instance mappings, read as maps on terms, fix `L ∪ V`.
- `ISRDF.skolemization` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn}, ISRDF.Admissible N G H V → ∃ νsk σ, νsk ∈ ISRDF.IMap N G ∧ ISRDF.FixesLV V σ ∧ ISRDF.Graph.mapT σ (ISRDF.Graph.inst νsk G) = G ∧ ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x`. **Lemma 5 (Skolemization)**, packaged: from an admissible `N` we get `ν_sk` and `σ` with the stated properties.

## Hypotheses: write `reader` and `why_needed`

- `hA` : `ISRDF.Admissible N G ∅ V`. named in s7, s11, s25. Facts derived from it: hνsk, hσ, hσG, hpair, hΓlex, hi, this. Non-triviality check: unchecked.

## Claims: write `reader` and `because`

- `c1` (case, line 683): `(∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G`
- `c2` (obtain, line 685, inside c1): `hνsk : νsk ∈ IMap N G; hσ : FixesLV V σ; hσG : Graph.mapT σ (Graph.inst νsk G) = G`
- `c3` (have, line 686, inside c1): `hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ∅) ∈ (R.base N).frame`
- `c4` (have, line 688, inside c1): `hΓlex : Graph.inst νsk G ⊆ Lex N`
- `c5` (rcases, line 689, inside c1): `hi : R.Inconsistent (Graph.inst νsk G)`
- `c6` (case, line 690, inside c1): `False`
- `c7` (case, line 693, inside c1): `False`
- `c8` (case, line 694): `R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame`
- `c9` (have, line 695, inside c8): `hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N`
- `c10` (obtain, line 698, inside c9): `hν : ν ∈ x`
- `c11` (obtain, line 702, inside c8): `hν₀ : ν₀ ∈ x`

## Steps: write `says`, and `reason` where marked

- `s1` (line 680, main line): `rw [Model.incoherent_iff]`
  - before: to show: (R.base N).herbrand.Incoherent N G ↔ R.Inconsistent G
  - after: left to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ∅) ∈ (R.base N).herbrand.I) ↔ R.Inconsistent G
  - cites: ISRDF.Model.incoherent_iff
- `s2` (line 681, main line): `simp only [Base.herbrand_brG]`
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ∅) ∈ (R.base N).herbrand.I) ↔ R.Inconsistent G
  - after: left to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) ↔ R.Inconsistent G
  - cites: ISRDF.Base.herbrand_brG
- `s3` (line 682, main line): `constructor`
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) ↔ R.Inconsistent G
  - after: splits into 2 goals: mp: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G; mpr: R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame
- `s4` (line 683, in c1): `· intro h …`
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G
  - after: this goal is finished
  - uses: hA
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex, ISRDF.Regime.inconsistent_map, ISRDF.Regime.mem_frame_iff, ISRDF.skolemization
- `s5` (line 683, in c1): `intro h`
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G
  - after: now known: h : ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame; left to show: R.Inconsistent G
- `s6` (line 684, in c1): `by_contra hcons`
  - before: to show: R.Inconsistent G
  - after: now known: hcons : ¬R.Inconsistent G; left to show: False
- `s7` (line 685, in c2): `obtain ⟨νsk, σ, hνsk, hσ, hσG, -⟩ := skolemization hA`
  - before: to show: False
  - after: now known: νsk : Bn → Term Iri Lit Bn; now known: σ : Term Iri Lit Bn → Term Iri Lit Bn; now known: hνsk : νsk ∈ IMap N G; now known: hσ : FixesLV V σ; now known: hσG : Graph.mapT σ (Graph.inst νsk G) = G
  - uses: hA
  - cites: ISRDF.skolemization
- `s8` (line 686, in c3): `have hpair := h {νsk} (by simpa using hνsk) (Set.singleton_nonempty _)`
  - before: to show: False
  - after: now known: hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ∅) ∈ (R.base N).frame
  - uses: h, hνsk
- `s9` (line 686, in c3): `simpa using hνsk` **closed by automation; give `reason` for the fact `{νsk} ⊆ IMap N G`**
  - before: to show: {νsk} ⊆ IMap N G
  - after: this goal is finished
  - uses: hνsk
- `s10` (line 687, in c1): `rw [Set.biUnion_singleton] at hpair`
  - before: to show: False
  - after: hpair changes from: (⋃ ν ∈ {νsk}, Graph.inst ν G, ∅) ∈ (R.base N).frame to: (Graph.inst νsk G, ∅) ∈ (R.base N).frame
  - uses: hpair
- `s11` (line 688, in c4): `have hΓlex : G.inst νsk ⊆ Lex N := Graph.inst_subset_lex hA.hG hνsk`
  - before: to show: False
  - after: now known: hΓlex : Graph.inst νsk G ⊆ Lex N
  - uses: hA, hνsk
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex
- `s12` (line 689, in c5): `rcases (R.mem_frame_iff hΓlex (Set.empty_subset _)).1 hpair with hi | ⟨t, ht, -⟩`
  - before: to show: False
  - after: now known: hi : R.Inconsistent (Graph.inst νsk G); splits into 2 goals: mp.inl: False; mp.inr: False
  - uses: hpair, hΓlex
  - cites: ISRDF.Regime.mem_frame_iff
- `s13` (line 690, in c6): `· apply hcons …`
  - before: to show: False
  - after: this goal is finished
  - uses: hcons, hi, hσ, hσG
  - cites: ISRDF.Regime.inconsistent_map
- `s14` (line 690, in c6): `apply hcons`
  - before: to show: False
  - after: left to show: R.Inconsistent G
  - uses: hcons
- `s15` (line 691, in c6): `have := R.inconsistent_map hσ hi`
  - before: to show: R.Inconsistent G
  - after: now known: this : R.Inconsistent (Graph.mapT σ (Graph.inst νsk G))
  - uses: hi, hσ
  - cites: ISRDF.Regime.inconsistent_map
- `s16` (line 692, in c6): `rwa [hσG] at this`
  - before: to show: R.Inconsistent G
  - after: this goal is finished
  - uses: hσG, this
- `s17` (line 693, in c7): `· exact ht`
  - before: to show: False
  - after: this goal is finished
  - uses: ht
- `s18` (line 693, in c7): `exact ht`
  - before: to show: False
  - after: this goal is finished
  - uses: ht
- `s19` (line 694, in c8): `· intro hi x hx hne …`
  - before: to show: R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame
  - after: this goal is finished
  - uses: hA
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex, ISRDF.Regime.inconsistent_map, ISRDF.Regime.inconsistent_mono, ISRDF.Regime.mem_frame_iff, ISRDF.fixesLV_subst
- `s20` (line 694, in c8): `intro hi x hx hne`
  - before: to show: R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame
  - after: now known: hi : R.Inconsistent G; now known: x : Set (Bn → Term Iri Lit Bn); now known: hx : x ⊆ IMap N G; now known: hne : x.Nonempty; left to show: (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame
- `s21` (line 695, in c9): `have hΓlex : (⋃ ν ∈ x, G.inst ν) ⊆ Lex N := by …`
  - before: to show: (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame
  - after: now known: hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N
  - uses: hA, hx
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex
- `s22` (line 696, in c9): `intro t ht`
  - before: to show: ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ ν ∈ x, Graph.inst ν G; left to show: t ∈ Lex N
- `s23` (line 697, in c9): `simp only [Set.mem_iUnion, exists_prop] at ht`
  - before: to show: t ∈ Lex N
  - after: ht changes from: t ∈ ⋃ ν ∈ x, Graph.inst ν G to: ∃ i ∈ x, t ∈ Graph.inst i G
  - uses: ht
- `s24` (line 698, in c10): `obtain ⟨ν, hν, ht⟩ := ht`
  - before: to show: t ∈ Lex N
  - after: now known: ν : Bn → Term Iri Lit Bn; now known: hν : ν ∈ x; ht changes from: ∃ i ∈ x, t ∈ Graph.inst i G to: t ∈ Graph.inst ν G
  - uses: ht
- `s25` (line 699, in c9): `exact Graph.inst_subset_lex hA.hG (hx hν) ht`
  - before: to show: t ∈ Lex N
  - after: this goal is finished
  - uses: hA, ht, hx, hν
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex
- `s26` (line 700, in c8): `rw [R.mem_frame_iff hΓlex (Set.empty_subset _)]`
  - before: to show: (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame
  - after: left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty (∅ ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - uses: hΓlex
  - cites: ISRDF.Regime.mem_frame_iff
- `s27` (line 701, in c8): `left`
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty (∅ ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G)
- `s28` (line 702, in c11): `obtain ⟨ν₀, hν₀⟩ := hne`
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G)
  - after: now known: ν₀ : Bn → Term Iri Lit Bn; now known: hν₀ : ν₀ ∈ x
  - uses: hne
- `s29` (line 703, in c8): `exact R.inconsistent_mono (Set.subset_biUnion_of_mem (u := fun ν => G.inst ν) hν₀) (R.inconsistent_map (fixesLV_subst V ν₀) hi)`
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G)
  - after: this goal is finished
  - uses: hi, hν₀
  - cites: ISRDF.Regime.inconsistent_map, ISRDF.Regime.inconsistent_mono, ISRDF.fixesLV_subst

## Weak points: write a note for the reader

- `C3-anonymous@s15` (step s15): an intermediate fact is introduced without a name; name it so the argument can refer to it
