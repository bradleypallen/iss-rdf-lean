# Drafting the prose of a layered argument

The Lean proof below has been taken apart mechanically into hypotheses, claims and
steps, with the state before and after each step. Write the words that go with them, for
a reader who does not read Lean. What you write is a candidate: it will be checked for
completeness by a tool, reviewed against the proof, and then read by that reader.

Write JSON to `proof-collaborator/arguments/ISRDF.recovery.prose.json`. A relative path here is relative to the root of the Lean project.
The file belongs in the same directory as this brief. Use exactly this shape:

```json
{
  "for_proof": "e3383532006f08c99178ff5d308a935865032ab74718a074b269e890f05c5d53",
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
/-- **Theorem 1 (Recovery).** For graphs `G, H` whose names lie in `N`, implication in the
fit models coincides with implication in the Herbrand model. -/
theorem recovery (B : Base N) {G H : Graph Iri Lit Bn} (hG : G.names ⊆ N) (hH : H.names ⊆ N) :
    FitEnt B G H ↔ B.herbrand.GEnt N G H := by
  constructor
  · intro h
    exact h _ B.herbrand_fit
  · intro hHerb M hM
    rw [Model.gEnt_iff]
    intro x hx hne S hS
    -- the ground graphs Γ and Δ of the proof
    set Γ : Graph Iri Lit Bn := ⋃ ν ∈ x, G.inst ν with hΓdef
    set Δ : Graph Iri Lit Bn := ⋃ μ ∈ IMap N H, {t ∈ H.inst μ | M.br t ∈ S μ} with hΔdef
    have hΓ : Γ ⊆ Lex N := by
      intro t ht
      simp only [hΓdef, Set.mem_iUnion, exists_prop] at ht
      obtain ⟨ν, hν, ht⟩ := ht
      exact Graph.inst_subset_lex hG (hx hν) ht
    have hΔ : Δ ⊆ Lex N := by
      intro t ht
      simp only [hΔdef, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at ht
      obtain ⟨μ, hμ, ht, -⟩ := ht
      exact Graph.inst_subset_lex hH hμ ht
    -- the corresponding pair holds in the Herbrand model
    have hpair : (Γ, Δ) ∈ B.frame := by
      have hgood := (B.herbrand.gEnt_iff).1 hHerb x hx hne (fun μ => Δ ∩ H.inst μ) (by
        intro μ hμ
        rw [Base.herbrand_brG]
        refine ⟨?_, Set.inter_subset_right⟩
        obtain ⟨b, hb⟩ := (hS μ hμ).1
        obtain ⟨t, ht, rfl⟩ := (hS μ hμ).2 hb
        refine ⟨t, ?_, ht⟩
        rw [hΔdef]
        exact Set.mem_biUnion hμ ⟨ht, hb⟩)
      simp only [Base.herbrand_brG] at hgood
      have hΔeq : (⋃ μ ∈ IMap N H, Δ ∩ H.inst μ) = Δ := by
        apply Set.Subset.antisymm
        · intro t ht
          simp only [Set.mem_iUnion, exists_prop] at ht
          obtain ⟨μ, -, ht, -⟩ := ht
          exact ht
        · intro t ht
          have ht' := ht
          simp only [hΔdef, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at ht'
          obtain ⟨μ, hμ, htμ, -⟩ := ht'
          exact Set.mem_biUnion hμ ⟨ht, htμ⟩
      rw [hΔeq] at hgood
      exact hgood
    have hrel : B.rel Γ Δ := B.rel_of_mem_frame hΓ hΔ hpair
    have hM' := (M.positional Γ Δ).1 (hM Γ Δ hΓ hΔ hrel)
    convert hM' using 2
    · simp only [hΓdef, Model.brG, Set.image_iUnion₂]
    · simp only [hΔdef, Model.brG, Set.image_iUnion₂]
      apply Set.iUnion₂_congr
      intro μ hμ
      apply Set.Subset.antisymm
      · intro b hb
        obtain ⟨t, ht, rfl⟩ := (hS μ hμ).2 hb
        exact ⟨t, ⟨ht, hb⟩, rfl⟩
      · rintro _ ⟨t, ⟨-, hb⟩, rfl⟩; exact hb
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
- `ISRDF.Graph.names`:

  ```lean
  /-- The names occurring in a graph. -/
  def names : Set (Term Iri Lit Bn) := {x | x.IsName ∧ ∃ t ∈ G, x ∈ t.terms}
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
- `ISRDF.Model.SentEnt`: Content entailment between *sets of atomic sentences* (Definition 7 with the atomic clause): `⊔ R⁺(B t)` over `Γ` against `⊔ R⁻(B t)` over `Δ`. This is the notion fitness (Definition 13) quantifies over.
- `ISRDF.Model.groundPos`: Definition 10: the generating pair of `⟦G⟧⁺` for ground `G`.
- `ISRDF.Model.groundNeg`: Definition 10: the generating pairs of `⟦G⟧⁻` for ground `G`.
- `ISRDF.Model.pos`: Definition 11: `⟦H⟧⁺ = ∇{⟦μ(H)⟧⁺ | μ}`, on generating sets.
- `ISRDF.Model.neg`: Definition 11: `⟦H⟧⁻ = ⊔{⟦μ(H)⟧⁻ | μ}`, on generating sets.
- `ISRDF.Model.GEnt`:

  ```lean
  /-- `⟦G⟧ |∼ ⟦H⟧` in `M`, for graphs. -/
  def GEnt (N : Set (Term Iri Lit Bn)) (G H : Graph Iri Lit Bn) : Prop :=
    CEnt M.I (M.pos N G) (M.neg N H)
  ```
- `ISRDF.Base`:

  ```lean
  /-- Definition 13: a base over `N`, with Containment on the lexicon. -/
  structure Base (N : Set (Term Iri Lit Bn)) where
    rel : Graph Iri Lit Bn → Graph Iri Lit Bn → Prop
    containment : ∀ Γ Δ, Γ ⊆ Lex N → Δ ⊆ Lex N → (Γ ∩ Δ).Nonempty → rel Γ Δ
  ```
- `ISRDF.Base.rel`: (no doc string)
- `ISRDF.Model.Fit`: Definition 13: `M` is fit for `B` iff every base implication holds in `M`.
- `ISRDF.Base.frame`: Definition 14: the frame induced by a base (bearers are the ground triples themselves, since the Herbrand bearer map is the identity).
- `ISRDF.Base.herbrand`:

  ```lean
  /-- Definition 15: the Herbrand model of a base. -/
  abbrev Base.herbrand (B : Base N) : Model Iri Lit Bn :=
    ⟨Term Iri Lit Bn, B.frame, fun x => x⟩
  ```
- `ISRDF.FitEnt`:

  ```lean
  /-- Implication in the set of models fit for `B` (Definition 7, last clause). -/
  def FitEnt (B : Base N) (G H : Graph Iri Lit Bn) : Prop :=
    ∀ M : Model Iri Lit Bn, M.Fit B → M.GEnt N G H
  ```

## Project lemmas the proof cites

- `ISRDF.Base.herbrand_brG` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N) (G : ISRDF.Graph Iri Lit Bn), B.herbrand.brG G = G`. (no doc string)
- `ISRDF.Base.herbrand_fit` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N), B.herbrand.Fit B`. The Herbrand model is fit for its base.
- `ISRDF.Base.rel_of_mem_frame` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N) {Γ Δ : ISRDF.Graph Iri Lit Bn}, Γ ⊆ ISRDF.Lex N → Δ ⊆ ISRDF.Lex N → (Γ, Δ) ∈ B.frame → B.rel Γ Δ`. (no doc string)
- `ISRDF.Graph.inst_subset_lex` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} {G : ISRDF.Graph Iri Lit Bn}, G.names ⊆ N → ∀ {ν : Bn → ISRDF.Term Iri Lit Bn}, ν ∈ ISRDF.IMap N G → ISRDF.Graph.inst ν G ⊆ ISRDF.Lex N`. (no doc string)
- `ISRDF.Model.gEnt_iff` : `∀ {Iri Lit Bn : Type} (M : ISRDF.Model Iri Lit Bn) {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn}, M.GEnt N G H ↔ ∀ x ⊆ ISRDF.IMap N G, x.Nonempty → ∀ (S : (Bn → ISRDF.Term Iri Lit Bn) → Set (ISRDF.Triple M.Obj)), (∀ μ ∈ ISRDF.IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (ISRDF.Graph.inst μ H)) → (⋃ ν ∈ x, M.brG (ISRDF.Graph.inst ν G), ⋃ μ ∈ ISRDF.IMap N H, S μ) ∈ M.I`. (no doc string)
- `ISRDF.Model.positional` : `∀ {Iri Lit Bn : Type} (M : ISRDF.Model Iri Lit Bn) (Γ Δ : ISRDF.Graph Iri Lit Bn), M.SentEnt Γ Δ ↔ (M.brG Γ, M.brG Δ) ∈ M.I`. **Proposition 1 (Positional criterion).**

## Hypotheses: write `reader` and `why_needed`

- `hG` : `G.names ⊆ N`. named in s15. Facts derived from it: hΓ, hrel, hM'. Non-triviality check: unchecked. (already written; you may leave it out)
- `hH` : `H.names ⊆ N`. named in s20. Facts derived from it: hΔ, hrel, hM'. Non-triviality check: unchecked. (already written; you may leave it out)

## Claims: write `reader` and `because`

- `c1` (case, line 425): `FitEnt B G H → B.herbrand.GEnt N G H` (already written; you may leave it out)
- `c2` (case, line 427): `B.herbrand.GEnt N G H → FitEnt B G H` (already written; you may leave it out)
- `c3` (set, line 431, inside c2): `hΓdef : Γ = ⋃ ν ∈ x, Graph.inst ν G` (already written; you may leave it out)
- `c4` (set, line 432, inside c2): `hΔdef : Δ = ⋃ μ ∈ IMap N H, {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}` (already written; you may leave it out)
- `c5` (have, line 433, inside c2): `hΓ : Γ ⊆ Lex N` (already written; you may leave it out)
- `c6` (obtain, line 436, inside c5): `hν : ν ∈ x` (already written; you may leave it out)
- `c7` (have, line 438, inside c2): `hΔ : Δ ⊆ Lex N` (already written; you may leave it out)
- `c8` (obtain, line 441, inside c7): `hμ : μ ∈ IMap N H` (already written; you may leave it out)
- `c9` (have, line 444, inside c2): `hpair : (Γ, Δ) ∈ B.frame` (already written; you may leave it out)
- `c10` (have, line 445, inside c9): `hgood : (⋃ ν ∈ x, B.herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.herbrand.I` (already written; you may leave it out)
- `c11` (obtain, line 449, inside c10): `hb : b ∈ S μ` (already written; you may leave it out)
- `c12` (obtain, line 450, inside c10): `ht : t ∈ Graph.inst μ H` (already written; you may leave it out)
- `c13` (have, line 455, inside c9): `hΔeq : ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H = Δ` (already written; you may leave it out)
- `c14` (case, line 457, inside c13): `⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ` (already written; you may leave it out)
- `c15` (case, line 461, inside c13): `Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H` (already written; you may leave it out)
- `c16` (have, line 462, inside c15): `ht' : t ∈ Δ` (already written; you may leave it out)
- `c17` (obtain, line 464, inside c15): `hμ : μ ∈ IMap N H; htμ : t ∈ Graph.inst μ H` (already written; you may leave it out)
- `c18` (have, line 468, inside c2): `hrel : B.rel Γ Δ` (already written; you may leave it out)
- `c19` (have, line 469, inside c2): `hM' : (M.brG Γ, M.brG Δ) ∈ M.I` (already written; you may leave it out)
- `c20` (case, line 471, inside c2): `⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ` (already written; you may leave it out)
- `c21` (case, line 472, inside c2): `⋃ μ ∈ IMap N H, S μ = M.brG Δ` (already written; you may leave it out)
- `c22` (case, line 476, inside c21): `S μ ⊆ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}` (already written; you may leave it out)
- `c23` (obtain, line 477, inside c22): `ht : t ∈ Graph.inst μ H` (already written; you may leave it out)
- `c24` (case, line 479, inside c21): `M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ` (already written; you may leave it out)

## Steps: write `says`, and `reason` where marked

- `s1` (line 424, main line): `constructor` (already written; you may leave it out)
  - before: to show: FitEnt B G H ↔ B.herbrand.GEnt N G H
  - after: splits into 2 goals: mp: FitEnt B G H → B.herbrand.GEnt N G H; mpr: B.herbrand.GEnt N G H → FitEnt B G H
- `s2` (line 425, in c1): `· intro h …` (already written; you may leave it out)
  - before: to show: FitEnt B G H → B.herbrand.GEnt N G H
  - after: this goal is finished
  - cites: ISRDF.Base.herbrand_fit
- `s3` (line 425, in c1): `intro h` (already written; you may leave it out)
  - before: to show: FitEnt B G H → B.herbrand.GEnt N G H
  - after: now known: h : FitEnt B G H; left to show: B.herbrand.GEnt N G H
- `s4` (line 426, in c1): `exact h _ B.herbrand_fit` (already written; you may leave it out)
  - before: to show: B.herbrand.GEnt N G H
  - after: this goal is finished
  - uses: h
  - cites: ISRDF.Base.herbrand_fit
- `s5` (line 427, in c2): `· intro hHerb M hM …` (already written; you may leave it out)
  - before: to show: B.herbrand.GEnt N G H → FitEnt B G H
  - after: this goal is finished
  - uses: hG, hH
  - cites: ISRDF.Base.herbrand_brG, ISRDF.Base.rel_of_mem_frame, ISRDF.Graph.inst_subset_lex, ISRDF.Model.gEnt_iff, ISRDF.Model.positional
- `s6` (line 427, in c2): `intro hHerb M hM` (already written; you may leave it out)
  - before: to show: B.herbrand.GEnt N G H → FitEnt B G H
  - after: now known: hHerb : B.herbrand.GEnt N G H; now known: M : Model Iri Lit Bn; now known: hM : M.Fit B; left to show: M.GEnt N G H
- `s7` (line 428, in c2): `rw [Model.gEnt_iff]` (already written; you may leave it out)
  - before: to show: M.GEnt N G H
  - after: left to show: ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple M.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (Graph.inst μ H)) → (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - cites: ISRDF.Model.gEnt_iff
- `s8` (line 429, in c2): `intro x hx hne S hS` (already written; you may leave it out)
  - before: to show: ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple M.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (Graph.inst μ H)) → (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: x : Set (Bn → Term Iri Lit Bn); now known: hx : x ⊆ IMap N G; now known: hne : x.Nonempty; now known: S : (Bn → Term Iri Lit Bn) → Set (Triple M.Obj); now known: hS : ∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (Graph.inst μ H); left to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
- `s9` (line 431, in c3): `set Γ : Graph Iri Lit Bn := ⋃ ν ∈ x, G.inst ν with hΓdef` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: Γ : Graph Iri Lit Bn; now known: hΓdef : Γ = ⋃ ν ∈ x, Graph.inst ν G
- `s10` (line 432, in c4): `set Δ : Graph Iri Lit Bn := ⋃ μ ∈ IMap N H, {t ∈ H.inst μ | M.br t ∈ S μ} with hΔdef` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: Δ : Graph Iri Lit Bn; now known: hΔdef : Δ = ⋃ μ ∈ IMap N H, {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
- `s11` (line 433, in c5): `have hΓ : Γ ⊆ Lex N := by …` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: hΓ : Γ ⊆ Lex N
  - uses: hG, hx, hΓdef
  - cites: ISRDF.Graph.inst_subset_lex
- `s12` (line 434, in c5): `intro t ht` (already written; you may leave it out)
  - before: to show: Γ ⊆ Lex N
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Γ; left to show: t ∈ Lex N
- `s13` (line 435, in c5): `simp only [hΓdef, Set.mem_iUnion, exists_prop] at ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: ht changes from: t ∈ Γ to: ∃ i ∈ x, t ∈ Graph.inst i G
  - uses: ht, hΓdef
- `s14` (line 436, in c6): `obtain ⟨ν, hν, ht⟩ := ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: now known: ν : Bn → Term Iri Lit Bn; now known: hν : ν ∈ x; ht changes from: ∃ i ∈ x, t ∈ Graph.inst i G to: t ∈ Graph.inst ν G
  - uses: ht
- `s15` (line 437, in c5): `exact Graph.inst_subset_lex hG (hx hν) ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: this goal is finished
  - uses: hG, ht, hx, hν
  - cites: ISRDF.Graph.inst_subset_lex
- `s16` (line 438, in c7): `have hΔ : Δ ⊆ Lex N := by …` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: hΔ : Δ ⊆ Lex N
  - uses: hH, hΔdef
  - cites: ISRDF.Graph.inst_subset_lex
- `s17` (line 439, in c7): `intro t ht` (already written; you may leave it out)
  - before: to show: Δ ⊆ Lex N
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Δ; left to show: t ∈ Lex N
- `s18` (line 440, in c7): `simp only [hΔdef, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: ht changes from: t ∈ Δ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H ∧ M.br t ∈ S i
  - uses: ht, hΔdef
- `s19` (line 441, in c8): `obtain ⟨μ, hμ, ht, -⟩ := ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; ht changes from: ∃ i ∈ IMap N H, t ∈ Graph.inst i H ∧ M.br t ∈ S i to: t ∈ Graph.inst μ H
  - uses: ht
- `s20` (line 442, in c7): `exact Graph.inst_subset_lex hH hμ ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: this goal is finished
  - uses: hH, ht, hμ
  - cites: ISRDF.Graph.inst_subset_lex
- `s21` (line 444, in c9): `have hpair : (Γ, Δ) ∈ B.frame := by …` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: hpair : (Γ, Δ) ∈ B.frame
  - uses: hHerb, hS, hne, hx, hΔdef
  - cites: ISRDF.Base.herbrand_brG, ISRDF.Model.gEnt_iff
- `s22` (line 445, in c10): `have hgood := (B.herbrand.gEnt_iff).1 hHerb x hx hne (fun μ => Δ ∩ H.inst μ) (by …` (already written; you may leave it out)
  - before: to show: (Γ, Δ) ∈ B.frame
  - after: now known: hgood : (⋃ ν ∈ x, B.herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.herbrand.I
  - uses: hHerb, hS, hne, hx, hΔdef
  - cites: ISRDF.Base.herbrand_brG, ISRDF.Model.gEnt_iff
- `s23` (line 446, in c10): `intro μ hμ` (already written; you may leave it out)
  - before: to show: ∀ μ ∈ IMap N H, (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ B.herbrand.brG (Graph.inst μ H)
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; left to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ B.herbrand.brG (Graph.inst μ H)
- `s24` (line 447, in c10): `rw [Base.herbrand_brG]` (already written; you may leave it out)
  - before: to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ B.herbrand.brG (Graph.inst μ H)
  - after: left to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ Graph.inst μ H
  - cites: ISRDF.Base.herbrand_brG
- `s25` (line 448, in c10): `refine ⟨?_, Set.inter_subset_right⟩` (already written; you may leave it out)
  - before: to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ Graph.inst μ H
  - after: left to show: (Δ ∩ Graph.inst μ H).Nonempty
- `s26` (line 449, in c11): `obtain ⟨b, hb⟩ := (hS μ hμ).1` (already written; you may leave it out)
  - before: to show: (Δ ∩ Graph.inst μ H).Nonempty
  - after: now known: b : Triple M.Obj; now known: hb : b ∈ S μ
  - uses: hS, hμ
- `s27` (line 450, in c12): `obtain ⟨t, ht, rfl⟩ := (hS μ hμ).2 hb` (already written; you may leave it out)
  - before: to show: (Δ ∩ Graph.inst μ H).Nonempty
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Graph.inst μ H; hb changes from: b ∈ S μ to: M.br t ∈ S μ
  - uses: hS, hb, hμ
- `s28` (line 451, in c10): `refine ⟨t, ?_, ht⟩` (already written; you may leave it out)
  - before: to show: (Δ ∩ Graph.inst μ H).Nonempty
  - after: left to show: t ∈ Δ
  - uses: ht
- `s29` (line 452, in c10): `rw [hΔdef]` (already written; you may leave it out)
  - before: to show: t ∈ Δ
  - after: left to show: t ∈ ⋃ μ ∈ IMap N H, {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - uses: hΔdef
- `s30` (line 453, in c10): `exact Set.mem_biUnion hμ ⟨ht, hb⟩` (already written; you may leave it out)
  - before: to show: t ∈ ⋃ μ ∈ IMap N H, {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - after: this goal is finished
  - uses: hb, ht, hμ
- `s31` (line 454, in c9): `simp only [Base.herbrand_brG] at hgood` (already written; you may leave it out)
  - before: to show: (Γ, Δ) ∈ B.frame
  - after: hgood changes from: (⋃ ν ∈ x, B.herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.herbrand.I to: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.frame
  - uses: hgood
  - cites: ISRDF.Base.herbrand_brG
- `s32` (line 455, in c13): `have hΔeq : (⋃ μ ∈ IMap N H, Δ ∩ H.inst μ) = Δ := by …` (already written; you may leave it out)
  - before: to show: (Γ, Δ) ∈ B.frame
  - after: now known: hΔeq : ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H = Δ
  - uses: hΔdef
- `s33` (line 456, in c13): `apply Set.Subset.antisymm` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H = Δ
  - after: splits into 2 goals: h₁: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ; h₂: Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
- `s34` (line 457, in c14): `· intro t ht …` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ
  - after: this goal is finished
- `s35` (line 457, in c14): `intro t ht` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H; left to show: t ∈ Δ
- `s36` (line 458, in c14): `simp only [Set.mem_iUnion, exists_prop] at ht` (already written; you may leave it out)
  - before: to show: t ∈ Δ
  - after: ht changes from: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H to: ∃ i ∈ IMap N H, t ∈ Δ ∩ Graph.inst i H
  - uses: ht
- `s37` (line 459, in c14): `obtain ⟨μ, -, ht, -⟩ := ht` (already written; you may leave it out)
  - before: to show: t ∈ Δ
  - after: now known: μ : Bn → Term Iri Lit Bn; ht changes from: ∃ i ∈ IMap N H, t ∈ Δ ∩ Graph.inst i H to: t ∈ Δ
  - uses: ht
- `s38` (line 460, in c14): `exact ht` (already written; you may leave it out)
  - before: to show: t ∈ Δ
  - after: this goal is finished
  - uses: ht
- `s39` (line 461, in c15): `· intro t ht …` (already written; you may leave it out)
  - before: to show: Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
  - after: this goal is finished
  - uses: hΔdef
- `s40` (line 461, in c15): `intro t ht` (already written; you may leave it out)
  - before: to show: Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Δ; left to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
- `s41` (line 462, in c16): `have ht' := ht` (already written; you may leave it out)
  - before: to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
  - after: now known: ht' : t ∈ Δ
  - uses: ht
- `s42` (line 463, in c15): `simp only [hΔdef, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at ht'` (already written; you may leave it out)
  - before: to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
  - after: ht' changes from: t ∈ Δ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H ∧ M.br t ∈ S i
  - uses: ht', hΔdef
- `s43` (line 464, in c17): `obtain ⟨μ, hμ, htμ, -⟩ := ht'` (already written; you may leave it out)
  - before: to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; now known: htμ : t ∈ Graph.inst μ H
  - uses: ht'
- `s44` (line 465, in c15): `exact Set.mem_biUnion hμ ⟨ht, htμ⟩` (already written; you may leave it out)
  - before: to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H
  - after: this goal is finished
  - uses: ht, htμ, hμ
- `s45` (line 466, in c9): `rw [hΔeq] at hgood` (already written; you may leave it out)
  - before: to show: (Γ, Δ) ∈ B.frame
  - after: hgood changes from: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.frame to: (⋃ ν ∈ x, Graph.inst ν G, Δ) ∈ B.frame
  - uses: hgood, hΔeq
- `s46` (line 467, in c9): `exact hgood` (already written; you may leave it out)
  - before: to show: (Γ, Δ) ∈ B.frame
  - after: this goal is finished
  - uses: hgood
- `s47` (line 468, in c18): `have hrel : B.rel Γ Δ := B.rel_of_mem_frame hΓ hΔ hpair` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: hrel : B.rel Γ Δ
  - uses: hpair, hΓ, hΔ
  - cites: ISRDF.Base.rel_of_mem_frame
- `s48` (line 469, in c19): `have hM' := (M.positional Γ Δ).1 (hM Γ Δ hΓ hΔ hrel)` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: now known: hM' : (M.brG Γ, M.brG Δ) ∈ M.I
  - uses: hM, hrel, hΓ, hΔ
  - cites: ISRDF.Model.positional
- `s49` (line 470, in c2): `convert hM' using 2` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I
  - after: splits into 2 goals: e'_3: ⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ; e'_4: ⋃ μ ∈ IMap N H, S μ = M.brG Δ
  - uses: hM'
- `s50` (line 471, in c20): `· simp only [hΓdef, Model.brG, Set.image_iUnion₂]` (already written; you may leave it out)
  - before: to show: ⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ
  - after: this goal is finished
  - uses: hΓdef
- `s51` (line 471, in c20): `simp only [hΓdef, Model.brG, Set.image_iUnion₂]` (already written; you may leave it out)
  - before: to show: ⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ
  - after: this goal is finished
  - uses: hΓdef
- `s52` (line 472, in c21): `· simp only [hΔdef, Model.brG, Set.image_iUnion₂] …` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, S μ = M.brG Δ
  - after: this goal is finished
  - uses: hS, hΔdef
- `s53` (line 472, in c21): `simp only [hΔdef, Model.brG, Set.image_iUnion₂]` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, S μ = M.brG Δ
  - after: left to show: ⋃ μ ∈ IMap N H, S μ = ⋃ i ∈ IMap N H, M.br '' {t | t ∈ Graph.inst i H ∧ M.br t ∈ S i}
  - uses: hΔdef
- `s54` (line 473, in c21): `apply Set.iUnion₂_congr` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, S μ = ⋃ i ∈ IMap N H, M.br '' {t | t ∈ Graph.inst i H ∧ M.br t ∈ S i}
  - after: left to show: ∀ i ∈ IMap N H, S i = M.br '' {t | t ∈ Graph.inst i H ∧ M.br t ∈ S i}
- `s55` (line 474, in c21): `intro μ hμ` (already written; you may leave it out)
  - before: to show: ∀ i ∈ IMap N H, S i = M.br '' {t | t ∈ Graph.inst i H ∧ M.br t ∈ S i}
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; left to show: S μ = M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
- `s56` (line 475, in c21): `apply Set.Subset.antisymm` (already written; you may leave it out)
  - before: to show: S μ = M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - after: splits into 2 goals: e'_4.h₁: S μ ⊆ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}; e'_4.h₂: M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ
- `s57` (line 476, in c22): `· intro b hb …` (already written; you may leave it out)
  - before: to show: S μ ⊆ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - after: this goal is finished
  - uses: hS, hμ
- `s58` (line 476, in c22): `intro b hb` (already written; you may leave it out)
  - before: to show: S μ ⊆ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - after: now known: b : Triple M.Obj; now known: hb : b ∈ S μ; left to show: b ∈ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
- `s59` (line 477, in c23): `obtain ⟨t, ht, rfl⟩ := (hS μ hμ).2 hb` (already written; you may leave it out)
  - before: to show: b ∈ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Graph.inst μ H; hb changes from: b ∈ S μ to: M.br t ∈ S μ; left to show: M.br t ∈ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - uses: hS, hb, hμ
- `s60` (line 478, in c22): `exact ⟨t, ⟨ht, hb⟩, rfl⟩` (already written; you may leave it out)
  - before: to show: M.br t ∈ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}
  - after: this goal is finished
  - uses: hb, ht
- `s61` (line 479, in c24): `· rintro _ ⟨t, ⟨-, hb⟩, rfl⟩; exact hb` (already written; you may leave it out)
  - before: to show: M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ
  - after: this goal is finished
- `s62` (line 479, in c24): `rintro _ ⟨t, ⟨-, hb⟩, rfl⟩` (already written; you may leave it out)
  - before: to show: M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ
  - after: now known: t : Triple (Term Iri Lit Bn); now known: hb : M.br t ∈ S μ; left to show: M.br t ∈ S μ
- `s63` (line 479, in c24): `exact hb` (already written; you may leave it out)
  - before: to show: M.br t ∈ S μ
  - after: this goal is finished
  - uses: hb

## Weak points: write a note for the reader

None.
