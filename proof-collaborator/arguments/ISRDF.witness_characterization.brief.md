# Drafting the prose of a layered argument

The Lean proof below has been taken apart mechanically into hypotheses, claims and
steps, with the state before and after each step. Write the words that go with them, for
a reader who does not read Lean. What you write is a candidate: it will be checked for
completeness by a tool, reviewed against the proof, and then read by that reader.

Write JSON to `proof-collaborator/arguments/ISRDF.witness_characterization.prose.json`. A relative path here is relative to the root of the Lean project.
The file belongs in the same directory as this brief. Use exactly this shape:

```json
{
  "for_proof": "86be0b50b81d3f7a7f1cca50aa4322a9ebe19d12c95a5bf780481d980f5f6e50",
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
/-- **Lemma 7 (Witness characterization).** -/
theorem witness_characterization {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    (R.base N).herbrand.GEnt N G H ↔ R.Entails G H := by
  rw [Model.gEnt_iff]
  simp only [Base.herbrand_brG]
  constructor
  · -- only if
    intro h
    by_contra hne
    simp only [Regime.Entails, SimpleEntails, not_or, not_exists] at hne
    obtain ⟨hcons, hnowit⟩ := hne
    obtain ⟨νsk, σ, hνsk, hσ, hσG, hσH⟩ := skolemization hA
    set Γ : Graph Iri Lit Bn := G.inst νsk with hΓdef
    have hΓcons : ¬ R.Inconsistent Γ := by
      intro hi
      apply hcons
      have := R.inconsistent_map hσ hi
      rwa [hσG] at this
    have hSne : ∀ μ ∈ IMap N H, (H.inst μ \ R.clPos Γ).Nonempty := by
      intro μ _
      rw [Set.sdiff_nonempty]
      intro hsub
      apply hnowit (fun b => σ (μ b))
      rw [← Graph.mapT_inst_of_fixes hσH]
      calc Graph.mapT σ (H.inst μ) ⊆ Graph.mapT σ (R.clPos Γ) := Graph.mapT_mono _ hsub
        _ ⊆ R.clPos (Graph.mapT σ Γ) := R.clPos_map hσ Γ
        _ = R.clPos G := by rw [hΓdef, hσG]
    have hpair := h {νsk} (by simpa using hνsk) (Set.singleton_nonempty _)
      (fun μ => H.inst μ \ R.clPos Γ) (fun μ hμ => ⟨hSne μ hμ, Set.sdiff_subset⟩)
    rw [Set.biUnion_singleton] at hpair
    have hΓlex : Γ ⊆ Lex N := Graph.inst_subset_lex hA.hG hνsk
    have hΔlex : (⋃ μ ∈ IMap N H, (H.inst μ \ R.clPos Γ)) ⊆ Lex N := by
      intro t ht
      simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨μ, hμ, ht, -⟩ := ht
      exact Graph.inst_subset_lex hA.hH hμ ht
    rcases (R.mem_frame_iff hΓlex hΔlex).1 hpair with hi | ⟨t, ht, htc⟩
    · exact hΓcons hi
    · simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨μ, -, -, hnot⟩ := ht
      exact hnot htc
  · -- if
    intro h x hx hne S hS
    have hΓlex : (⋃ ν ∈ x, G.inst ν) ⊆ Lex N := by
      intro t ht
      simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨ν, hν, ht⟩ := ht
      exact Graph.inst_subset_lex hA.hG (hx hν) ht
    have hΔlex : (⋃ μ ∈ IMap N H, S μ) ⊆ Lex N := by
      intro t ht
      simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨μ, hμ, ht⟩ := ht
      exact Graph.inst_subset_lex hA.hH hμ ((hS μ hμ).2 ht)
    rw [R.mem_frame_iff hΓlex hΔlex]
    obtain ⟨ν₀, hν₀⟩ := hne
    have hsub : G.inst ν₀ ⊆ ⋃ ν ∈ x, G.inst ν := Set.subset_biUnion_of_mem (u := fun ν => G.inst ν) hν₀
    rcases h with hi | ⟨μ₀, hμ₀⟩
    · left
      exact R.inconsistent_mono hsub (R.inconsistent_map (fixesLV_subst V ν₀) hi)
    · right
      have hμ' := witness_coordinate R hA hμ₀ (hx hν₀)
      obtain ⟨b, hb⟩ := (hS _ hμ').1
      refine ⟨b, Set.mem_biUnion hμ' hb, ?_⟩
      have hb' := (hS _ hμ').2 hb
      rw [← Graph.inst_inst] at hb'
      have hchain : Graph.inst ν₀ (H.inst μ₀) ⊆ R.clPos (⋃ ν ∈ x, G.inst ν) :=
        calc Graph.inst ν₀ (H.inst μ₀) ⊆ Graph.inst ν₀ (R.clPos G) := Graph.inst_mono _ hμ₀
          _ ⊆ R.clPos (G.inst ν₀) := R.clPos_map (fixesLV_subst V ν₀) G
          _ ⊆ R.clPos (⋃ ν ∈ x, G.inst ν) := R.clPos_mono hsub
      exact hchain hb'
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
- `ISRDF.Model.groundNeg`: Definition 10: the generating pairs of `⟦G⟧⁻` for ground `G`.
- `ISRDF.Model.pos`: Definition 11: `⟦H⟧⁺ = ∇{⟦μ(H)⟧⁺ | μ}`, on generating sets.
- `ISRDF.Model.neg`: Definition 11: `⟦H⟧⁻ = ⊔{⟦μ(H)⟧⁻ | μ}`, on generating sets.
- `ISRDF.Model.GEnt`:

  ```lean
  /-- `⟦G⟧ |∼ ⟦H⟧` in `M`, for graphs. -/
  def GEnt (N : Set (Term Iri Lit Bn)) (G H : Graph Iri Lit Bn) : Prop :=
    CEnt M.I (M.pos N G) (M.neg N H)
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
- `ISRDF.Admissible.hH` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn} {V : Set Iri}, ISRDF.Admissible N G H V → H.names ⊆ N`. (no doc string)
- `ISRDF.Base.herbrand_brG` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N) (G : ISRDF.Graph Iri Lit Bn), B.herbrand.brG G = G`. (no doc string)
- `ISRDF.Graph.inst_inst` : `∀ {Iri Lit Bn : Type} (G : ISRDF.Graph Iri Lit Bn) (ν μ : Bn → ISRDF.Term Iri Lit Bn), ISRDF.Graph.inst ν (ISRDF.Graph.inst μ G) = ISRDF.Graph.inst (fun b => ISRDF.Term.subst ν (μ b)) G`. (no doc string)
- `ISRDF.Graph.inst_mono` : `∀ {Iri Lit Bn : Type} {G H : ISRDF.Graph Iri Lit Bn} (μ : Bn → ISRDF.Term Iri Lit Bn), G ⊆ H → ISRDF.Graph.inst μ G ⊆ ISRDF.Graph.inst μ H`. (no doc string)
- `ISRDF.Graph.inst_subset_lex` : `∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} {G : ISRDF.Graph Iri Lit Bn}, G.names ⊆ N → ∀ {ν : Bn → ISRDF.Term Iri Lit Bn}, ν ∈ ISRDF.IMap N G → ISRDF.Graph.inst ν G ⊆ ISRDF.Lex N`. (no doc string)
- `ISRDF.Graph.mapT_inst_of_fixes` : `∀ {Iri Lit Bn : Type} {H : ISRDF.Graph Iri Lit Bn} {σ : ISRDF.Term Iri Lit Bn → ISRDF.Term Iri Lit Bn}, (∀ t ∈ H, ∀ x ∈ t.terms, σ x = x) → ∀ (μ : Bn → ISRDF.Term Iri Lit Bn), ISRDF.Graph.mapT σ (ISRDF.Graph.inst μ H) = ISRDF.Graph.inst (fun b => σ (μ b)) H`. `σ(μ(H)) = (σ ∘ μ)(H)` when `σ` fixes the names of `H`.
- `ISRDF.Graph.mapT_mono` : `∀ {Iri Lit Bn : Type} {G H : ISRDF.Graph Iri Lit Bn} (f : ISRDF.Term Iri Lit Bn → ISRDF.Term Iri Lit Bn), G ⊆ H → ISRDF.Graph.mapT f G ⊆ ISRDF.Graph.mapT f H`. (no doc string)
- `ISRDF.Model.gEnt_iff` : `∀ {Iri Lit Bn : Type} (M : ISRDF.Model Iri Lit Bn) {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn}, M.GEnt N G H ↔ ∀ x ⊆ ISRDF.IMap N G, x.Nonempty → ∀ (S : (Bn → ISRDF.Term Iri Lit Bn) → Set (ISRDF.Triple M.Obj)), (∀ μ ∈ ISRDF.IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (ISRDF.Graph.inst μ H)) → (⋃ ν ∈ x, M.brG (ISRDF.Graph.inst ν G), ⋃ μ ∈ ISRDF.IMap N H, S μ) ∈ M.I`. (no doc string)
- `ISRDF.Regime.clPos_map` : `∀ {Iri Lit Bn : Type} {V : Set Iri} (R : ISRDF.Regime Iri Lit Bn V) {ρ : ISRDF.Term Iri Lit Bn → ISRDF.Term Iri Lit Bn}, ISRDF.FixesLV V ρ → ∀ (X : ISRDF.Graph Iri Lit Bn), ISRDF.Graph.mapT ρ (R.clPos X) ⊆ R.clPos (ISRDF.Graph.mapT ρ X)`. (no doc string)
- `ISRDF.Regime.clPos_mono` : `∀ {Iri Lit Bn : Type} {V : Set Iri} (R : ISRDF.Regime Iri Lit Bn V) {X Y : ISRDF.Graph Iri Lit Bn}, X ⊆ Y → R.clPos X ⊆ R.clPos Y`. (no doc string)
- `ISRDF.Regime.inconsistent_map` : `∀ {Iri Lit Bn : Type} {V : Set Iri} (R : ISRDF.Regime Iri Lit Bn V) {ρ : ISRDF.Term Iri Lit Bn → ISRDF.Term Iri Lit Bn}, ISRDF.FixesLV V ρ → ∀ {X : ISRDF.Graph Iri Lit Bn}, R.Inconsistent X → R.Inconsistent (ISRDF.Graph.mapT ρ X)`. (no doc string)
- `ISRDF.Regime.inconsistent_mono` : `∀ {Iri Lit Bn : Type} {V : Set Iri} (R : ISRDF.Regime Iri Lit Bn V) {X Y : ISRDF.Graph Iri Lit Bn}, X ⊆ Y → R.Inconsistent X → R.Inconsistent Y`. (no doc string)
- `ISRDF.Regime.mem_frame_iff` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)} (R : ISRDF.Regime Iri Lit Bn V) {Γ Δ : ISRDF.Graph Iri Lit Bn}, Γ ⊆ ISRDF.Lex N → Δ ⊆ ISRDF.Lex N → ((Γ, Δ) ∈ (R.base N).frame ↔ R.Inconsistent Γ ∨ Set.Nonempty (Δ ∩ R.clPos Γ))`. In the Herbrand model of `B_R`, a pair of ground graphs over `N` is a good implication iff `Γ` is `R`-inconsistent or `Δ` meets `cl_R(Γ)`.
- `ISRDF.fixesLV_subst` : `∀ {Iri Lit Bn : Type} (V : Set Iri) (μ : Bn → ISRDF.Term Iri Lit Bn), ISRDF.FixesLV V (ISRDF.Term.subst μ)`. Instance mappings, read as maps on terms, fix `L ∪ V`.
- `ISRDF.skolemization` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn}, ISRDF.Admissible N G H V → ∃ νsk σ, νsk ∈ ISRDF.IMap N G ∧ ISRDF.FixesLV V σ ∧ ISRDF.Graph.mapT σ (ISRDF.Graph.inst νsk G) = G ∧ ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x`. **Lemma 5 (Skolemization)**, packaged: from an admissible `N` we get `ν_sk` and `σ` with the stated properties.
- `ISRDF.witness_coordinate` : `∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)} (R : ISRDF.Regime Iri Lit Bn V) {G H : ISRDF.Graph Iri Lit Bn}, ISRDF.Admissible N G H V → ∀ {μ₀ : Bn → ISRDF.Term Iri Lit Bn}, ISRDF.Graph.inst μ₀ H ⊆ R.clPos G → ∀ {ν₀ : Bn → ISRDF.Term Iri Lit Bn}, ν₀ ∈ ISRDF.IMap N G → (fun b => ISRDF.Term.subst ν₀ (μ₀ b)) ∈ ISRDF.IMap N H`. **Lemma 4 (Witness coordinate)**: if `μ₀(H) ⊆ X` with `X` over `G`'s terms and `V`, and `ν₀ ∈ IMap N G`, then `ν₀ ∘ μ₀ ∈ IMap N H`. Stated for `X = cl_R(G) \ {⊥}`.

## Hypotheses: write `reader` and `why_needed`

- `hA` : `ISRDF.Admissible N G H V`. named in s9, s27, s32, s46, s51, s61. Facts derived from it: hνsk, hσ, hσG, hσH, hΓdef, hΓcons, this, hSne, hpair, hΓlex, hΔlex, hi, hμ', hb, hb'. Non-triviality check: unchecked. (already written; you may leave it out)

## Claims: write `reader` and `because`

- `c1` (case, line 612): `(∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H` (already written; you may leave it out)
- `c2` (obtain, line 616, inside c1): `hcons : ¬R.Inconsistent G; hnowit : ∀ (x : Bn → Term Iri Lit Bn), ¬Graph.inst x H ⊆ R.clPos G` (already written; you may leave it out)
- `c3` (obtain, line 617, inside c1): `hνsk : νsk ∈ IMap N G; hσ : FixesLV V σ; hσG : Graph.mapT σ (Graph.inst νsk G) = G; hσH : ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x` (already written; you may leave it out)
- `c4` (set, line 618, inside c1): `hΓdef : Γ = Graph.inst νsk G` (already written; you may leave it out)
- `c5` (have, line 619, inside c1): `hΓcons : ¬R.Inconsistent Γ` (already written; you may leave it out)
- `c6` (have, line 624, inside c1): `hSne : ∀ μ ∈ IMap N H, Set.Nonempty (Graph.inst μ H \ R.clPos Γ)` (already written; you may leave it out)
- `c7` (have, line 633, inside c1): `hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame` (already written; you may leave it out)
- `c8` (have, line 636, inside c1): `hΓlex : Γ ⊆ Lex N` (already written; you may leave it out)
- `c9` (have, line 637, inside c1): `hΔlex : ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ ⊆ Lex N` (already written; you may leave it out)
- `c10` (obtain, line 640, inside c9): `hμ : μ ∈ IMap N H` (already written; you may leave it out)
- `c11` (rcases, line 642, inside c1): `hi : R.Inconsistent Γ` (already written; you may leave it out)
- `c12` (case, line 643, inside c1): `False` (already written; you may leave it out)
- `c13` (case, line 644, inside c1): `False` (already written; you may leave it out)
- `c14` (obtain, line 645, inside c13): `hnot : t ∉ R.clPos Γ` (already written; you may leave it out)
- `c15` (case, line 647): `R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame` (already written; you may leave it out)
- `c16` (have, line 649, inside c15): `hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N` (already written; you may leave it out)
- `c17` (obtain, line 652, inside c16): `hν : ν ∈ x` (already written; you may leave it out)
- `c18` (have, line 654, inside c15): `hΔlex : ⋃ μ ∈ IMap N H, S μ ⊆ Lex N` (already written; you may leave it out)
- `c19` (obtain, line 657, inside c18): `hμ : μ ∈ IMap N H` (already written; you may leave it out)
- `c20` (obtain, line 660, inside c15): `hν₀ : ν₀ ∈ x` (already written; you may leave it out)
- `c21` (have, line 661, inside c15): `hsub : Graph.inst ν₀ G ⊆ ⋃ ν ∈ x, Graph.inst ν G` (already written; you may leave it out)
- `c22` (rcases, line 662, inside c15): `hi : R.Inconsistent G` (already written; you may leave it out)
- `c23` (case, line 663, inside c15): `R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))` (already written; you may leave it out)
- `c24` (case, line 665, inside c15): `R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))` (already written; you may leave it out)
- `c25` (have, line 666, inside c24): `hμ' : (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H` (already written; you may leave it out)
- `c26` (obtain, line 667, inside c24): `hb : b ∈ S fun b => Term.subst ν₀ (μ₀ b)` (already written; you may leave it out)
- `c27` (have, line 669, inside c24): `hb' : b ∈ Graph.inst (fun b => Term.subst ν₀ (μ₀ b)) H` (already written; you may leave it out)
- `c28` (have, line 671, inside c24): `hchain : Graph.inst ν₀ (Graph.inst μ₀ H) ⊆ R.clPos (⋃ ν ∈ x, Graph.inst ν G)` (already written; you may leave it out)

## Steps: write `says`, and `reason` where marked

- `s1` (line 609, main line): `rw [Model.gEnt_iff]` (already written; you may leave it out)
  - before: to show: (R.base N).herbrand.GEnt N G H ↔ R.Entails G H
  - after: left to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (R.base N).herbrand.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ (R.base N).herbrand.brG (Graph.inst μ H)) → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).herbrand.I) ↔ R.Entails G H
  - cites: ISRDF.Model.gEnt_iff
- `s2` (line 610, main line): `simp only [Base.herbrand_brG]` (already written; you may leave it out)
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (R.base N).herbrand.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ (R.base N).herbrand.brG (Graph.inst μ H)) → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).herbrand.I) ↔ R.Entails G H
  - after: left to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) ↔ R.Entails G H
  - cites: ISRDF.Base.herbrand_brG
- `s3` (line 611, main line): `constructor` (already written; you may leave it out)
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) ↔ R.Entails G H
  - after: splits into 2 goals: mp: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H; mpr: R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame
- `s4` (line 612, in c1): `· -- only if …` (already written; you may leave it out)
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H
  - after: this goal is finished
  - uses: hA
  - cites: ISRDF.Admissible.hG, ISRDF.Admissible.hH, ISRDF.Graph.inst_subset_lex, ISRDF.Graph.mapT_inst_of_fixes, ISRDF.Graph.mapT_mono, ISRDF.Regime.clPos_map, ISRDF.Regime.inconsistent_map, ISRDF.Regime.mem_frame_iff, ISRDF.skolemization
- `s5` (line 613, in c1): `intro h` (already written; you may leave it out)
  - before: to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H
  - after: now known: h : ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame; left to show: R.Entails G H
- `s6` (line 614, in c1): `by_contra hne` (already written; you may leave it out)
  - before: to show: R.Entails G H
  - after: now known: hne : ¬R.Entails G H; left to show: False
- `s7` (line 615, in c1): `simp only [Regime.Entails, SimpleEntails, not_or, not_exists] at hne` (already written; you may leave it out)
  - before: to show: False
  - after: hne changes from: ¬R.Entails G H to: ¬R.Inconsistent G ∧ ∀ (x : Bn → Term Iri Lit Bn), ¬Graph.inst x H ⊆ R.clPos G
  - uses: hne
- `s8` (line 616, in c2): `obtain ⟨hcons, hnowit⟩ := hne` (already written; you may leave it out)
  - before: to show: False
  - after: now known: hcons : ¬R.Inconsistent G; now known: hnowit : ∀ (x : Bn → Term Iri Lit Bn), ¬Graph.inst x H ⊆ R.clPos G
  - uses: hne
- `s9` (line 617, in c3): `obtain ⟨νsk, σ, hνsk, hσ, hσG, hσH⟩ := skolemization hA` (already written; you may leave it out)
  - before: to show: False
  - after: now known: νsk : Bn → Term Iri Lit Bn; now known: σ : Term Iri Lit Bn → Term Iri Lit Bn; now known: hνsk : νsk ∈ IMap N G; now known: hσ : FixesLV V σ; now known: hσG : Graph.mapT σ (Graph.inst νsk G) = G; now known: hσH : ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x
  - uses: hA
  - cites: ISRDF.skolemization
- `s10` (line 618, in c4): `set Γ : Graph Iri Lit Bn := G.inst νsk with hΓdef` (already written; you may leave it out)
  - before: to show: False
  - after: now known: Γ : Graph Iri Lit Bn; now known: hΓdef : Γ = Graph.inst νsk G; hσG changes from: Graph.mapT σ (Graph.inst νsk G) = G to: Graph.mapT σ Γ = G
- `s11` (line 619, in c5): `have hΓcons : ¬ R.Inconsistent Γ := by …` (already written; you may leave it out)
  - before: to show: False
  - after: now known: hΓcons : ¬R.Inconsistent Γ
  - uses: hcons, hσ, hσG
  - cites: ISRDF.Regime.inconsistent_map
- `s12` (line 620, in c5): `intro hi` (already written; you may leave it out)
  - before: to show: ¬R.Inconsistent Γ
  - after: now known: hi : R.Inconsistent Γ; left to show: False
- `s13` (line 621, in c5): `apply hcons` (already written; you may leave it out)
  - before: to show: False
  - after: left to show: R.Inconsistent G
  - uses: hcons
- `s14` (line 622, in c5): `have := R.inconsistent_map hσ hi` (already written; you may leave it out)
  - before: to show: R.Inconsistent G
  - after: now known: this : R.Inconsistent (Graph.mapT σ Γ)
  - uses: hi, hσ
  - cites: ISRDF.Regime.inconsistent_map
- `s15` (line 623, in c5): `rwa [hσG] at this` (already written; you may leave it out)
  - before: to show: R.Inconsistent G
  - after: this goal is finished
  - uses: hσG, this
- `s16` (line 624, in c6): `have hSne : ∀ μ ∈ IMap N H, (H.inst μ \ R.clPos Γ).Nonempty := by …` (already written; you may leave it out)
  - before: to show: False
  - after: now known: hSne : ∀ μ ∈ IMap N H, Set.Nonempty (Graph.inst μ H \ R.clPos Γ)
  - uses: hnowit, hΓdef, hσ, hσG, hσH
  - cites: ISRDF.Graph.mapT_inst_of_fixes, ISRDF.Graph.mapT_mono, ISRDF.Regime.clPos_map
- `s17` (line 625, in c6): `intro μ _` (already written; you may leave it out)
  - before: to show: ∀ μ ∈ IMap N H, Set.Nonempty (Graph.inst μ H \ R.clPos Γ)
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: a✝ : μ ∈ IMap N H; left to show: Set.Nonempty (Graph.inst μ H \ R.clPos Γ)
- `s18` (line 626, in c6): `rw [Set.sdiff_nonempty]` (already written; you may leave it out)
  - before: to show: Set.Nonempty (Graph.inst μ H \ R.clPos Γ)
  - after: left to show: ¬Graph.inst μ H ⊆ R.clPos Γ
- `s19` (line 627, in c6): `intro hsub` (already written; you may leave it out)
  - before: to show: ¬Graph.inst μ H ⊆ R.clPos Γ
  - after: now known: hsub : Graph.inst μ H ⊆ R.clPos Γ; left to show: False
- `s20` (line 628, in c6): `apply hnowit (fun b => σ (μ b))` (already written; you may leave it out)
  - before: to show: False
  - after: left to show: Graph.inst (fun b => σ (μ b)) H ⊆ R.clPos G
  - uses: hnowit
- `s21` (line 629, in c6): `rw [← Graph.mapT_inst_of_fixes hσH]` (already written; you may leave it out)
  - before: to show: Graph.inst (fun b => σ (μ b)) H ⊆ R.clPos G
  - after: left to show: Graph.mapT σ (Graph.inst μ H) ⊆ R.clPos G
  - uses: hσH
  - cites: ISRDF.Graph.mapT_inst_of_fixes
- `s22` (line 630, in c6): `calc Graph.mapT σ (H.inst μ) ⊆ Graph.mapT σ (R.clPos Γ) := Graph.mapT_mono _ hsub …` (already written; you may leave it out)
  - before: to show: Graph.mapT σ (Graph.inst μ H) ⊆ R.clPos G
  - after: this goal is finished
  - uses: hsub, hΓdef, hσ, hσG
  - cites: ISRDF.Graph.mapT_mono, ISRDF.Regime.clPos_map
- `s23` (line 632, in c6): `rw [hΓdef, hσG]` (already written; you may leave it out)
  - before: to show: R.clPos (Graph.mapT σ Γ) = R.clPos G
  - after: this goal is finished
  - uses: hΓdef, hσG
- `s24` (line 633, in c7): `have hpair := h {νsk} (by simpa using hνsk) (Set.singleton_nonempty _) …` (already written; you may leave it out)
  - before: to show: False
  - after: now known: hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame
  - uses: h, hSne, hνsk
- `s25` (line 633, in c7): `simpa using hνsk` **closed by automation; give `reason` for the fact `{νsk} ⊆ IMap N G`** (already written; you may leave it out)
  - before: to show: {νsk} ⊆ IMap N G
  - after: this goal is finished
  - uses: hνsk
- `s26` (line 635, in c1): `rw [Set.biUnion_singleton] at hpair` (already written; you may leave it out)
  - before: to show: False
  - after: hpair changes from: (⋃ ν ∈ {νsk}, Graph.inst ν G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame to: (Graph.inst νsk G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame
  - uses: hpair
- `s27` (line 636, in c8): `have hΓlex : Γ ⊆ Lex N := Graph.inst_subset_lex hA.hG hνsk` (already written; you may leave it out)
  - before: to show: False
  - after: now known: hΓlex : Γ ⊆ Lex N
  - uses: hA, hνsk
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex
- `s28` (line 637, in c9): `have hΔlex : (⋃ μ ∈ IMap N H, (H.inst μ \ R.clPos Γ)) ⊆ Lex N := by …` (already written; you may leave it out)
  - before: to show: False
  - after: now known: hΔlex : ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ ⊆ Lex N
  - uses: hA
  - cites: ISRDF.Admissible.hH, ISRDF.Graph.inst_subset_lex
- `s29` (line 638, in c9): `intro t ht` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ ⊆ Lex N
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ; left to show: t ∈ Lex N
- `s30` (line 639, in c9): `simp only [Set.mem_iUnion, exists_prop] at ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: ht changes from: t ∈ ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H \ R.clPos Γ
  - uses: ht
- `s31` (line 640, in c10): `obtain ⟨μ, hμ, ht, -⟩ := ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; ht changes from: ∃ i ∈ IMap N H, t ∈ Graph.inst i H \ R.clPos Γ to: t ∈ Graph.inst μ H
  - uses: ht
- `s32` (line 641, in c9): `exact Graph.inst_subset_lex hA.hH hμ ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: this goal is finished
  - uses: hA, ht, hμ
  - cites: ISRDF.Admissible.hH, ISRDF.Graph.inst_subset_lex
- `s33` (line 642, in c11): `rcases (R.mem_frame_iff hΓlex hΔlex).1 hpair with hi | ⟨t, ht, htc⟩` (already written; you may leave it out)
  - before: to show: False
  - after: now known: hi : R.Inconsistent Γ; splits into 2 goals: mp.inl: False; mp.inr: False
  - uses: hpair, hΓlex, hΔlex
  - cites: ISRDF.Regime.mem_frame_iff
- `s34` (line 643, in c12): `· exact hΓcons hi` (already written; you may leave it out)
  - before: to show: False
  - after: this goal is finished
  - uses: hi, hΓcons
- `s35` (line 643, in c12): `exact hΓcons hi` (already written; you may leave it out)
  - before: to show: False
  - after: this goal is finished
  - uses: hi, hΓcons
- `s36` (line 644, in c13): `· simp only [Set.mem_iUnion, exists_prop] at ht …` (already written; you may leave it out)
  - before: to show: False
  - after: this goal is finished
  - uses: ht, htc
- `s37` (line 644, in c13): `simp only [Set.mem_iUnion, exists_prop] at ht` (already written; you may leave it out)
  - before: to show: False
  - after: ht changes from: t ∈ ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H \ R.clPos Γ
  - uses: ht
- `s38` (line 645, in c14): `obtain ⟨μ, -, -, hnot⟩ := ht` (already written; you may leave it out)
  - before: to show: False
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: hnot : t ∉ R.clPos Γ
  - uses: ht
- `s39` (line 646, in c13): `exact hnot htc` (already written; you may leave it out)
  - before: to show: False
  - after: this goal is finished
  - uses: hnot, htc
- `s40` (line 647, in c15): `· -- if …` (already written; you may leave it out)
  - before: to show: R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame
  - after: this goal is finished
  - uses: hA
  - cites: ISRDF.Admissible.hG, ISRDF.Admissible.hH, ISRDF.Graph.inst_inst, ISRDF.Graph.inst_mono, ISRDF.Graph.inst_subset_lex, ISRDF.Regime.clPos_map, ISRDF.Regime.clPos_mono, ISRDF.Regime.inconsistent_map, ISRDF.Regime.inconsistent_mono, ISRDF.Regime.mem_frame_iff, ISRDF.fixesLV_subst, ISRDF.witness_coordinate
- `s41` (line 648, in c15): `intro h x hx hne S hS` (already written; you may leave it out)
  - before: to show: R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame
  - after: now known: h : R.Entails G H; now known: x : Set (Bn → Term Iri Lit Bn); now known: hx : x ⊆ IMap N G; now known: hne : x.Nonempty; now known: S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn)); now known: hS : ∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H; left to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame
- `s42` (line 649, in c16): `have hΓlex : (⋃ ν ∈ x, G.inst ν) ⊆ Lex N := by …` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame
  - after: now known: hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N
  - uses: hA, hx
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex
- `s43` (line 650, in c16): `intro t ht` (already written; you may leave it out)
  - before: to show: ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ ν ∈ x, Graph.inst ν G; left to show: t ∈ Lex N
- `s44` (line 651, in c16): `simp only [Set.mem_iUnion, exists_prop] at ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: ht changes from: t ∈ ⋃ ν ∈ x, Graph.inst ν G to: ∃ i ∈ x, t ∈ Graph.inst i G
  - uses: ht
- `s45` (line 652, in c17): `obtain ⟨ν, hν, ht⟩ := ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: now known: ν : Bn → Term Iri Lit Bn; now known: hν : ν ∈ x; ht changes from: ∃ i ∈ x, t ∈ Graph.inst i G to: t ∈ Graph.inst ν G
  - uses: ht
- `s46` (line 653, in c16): `exact Graph.inst_subset_lex hA.hG (hx hν) ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: this goal is finished
  - uses: hA, ht, hx, hν
  - cites: ISRDF.Admissible.hG, ISRDF.Graph.inst_subset_lex
- `s47` (line 654, in c18): `have hΔlex : (⋃ μ ∈ IMap N H, S μ) ⊆ Lex N := by …` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame
  - after: now known: hΔlex : ⋃ μ ∈ IMap N H, S μ ⊆ Lex N
  - uses: hA, hS
  - cites: ISRDF.Admissible.hH, ISRDF.Graph.inst_subset_lex
- `s48` (line 655, in c18): `intro t ht` (already written; you may leave it out)
  - before: to show: ⋃ μ ∈ IMap N H, S μ ⊆ Lex N
  - after: now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ μ ∈ IMap N H, S μ; left to show: t ∈ Lex N
- `s49` (line 656, in c18): `simp only [Set.mem_iUnion, exists_prop] at ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: ht changes from: t ∈ ⋃ μ ∈ IMap N H, S μ to: ∃ i ∈ IMap N H, t ∈ S i
  - uses: ht
- `s50` (line 657, in c19): `obtain ⟨μ, hμ, ht⟩ := ht` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; ht changes from: ∃ i ∈ IMap N H, t ∈ S i to: t ∈ S μ
  - uses: ht
- `s51` (line 658, in c18): `exact Graph.inst_subset_lex hA.hH hμ ((hS μ hμ).2 ht)` (already written; you may leave it out)
  - before: to show: t ∈ Lex N
  - after: this goal is finished
  - uses: hA, hS, ht, hμ
  - cites: ISRDF.Admissible.hH, ISRDF.Graph.inst_subset_lex
- `s52` (line 659, in c15): `rw [R.mem_frame_iff hΓlex hΔlex]` (already written; you may leave it out)
  - before: to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame
  - after: left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - uses: hΓlex, hΔlex
  - cites: ISRDF.Regime.mem_frame_iff
- `s53` (line 660, in c20): `obtain ⟨ν₀, hν₀⟩ := hne` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: now known: ν₀ : Bn → Term Iri Lit Bn; now known: hν₀ : ν₀ ∈ x
  - uses: hne
- `s54` (line 661, in c21): `have hsub : G.inst ν₀ ⊆ ⋃ ν ∈ x, G.inst ν := Set.subset_biUnion_of_mem (u := fun ν => G.inst ν) hν₀` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: now known: hsub : Graph.inst ν₀ G ⊆ ⋃ ν ∈ x, Graph.inst ν G
  - uses: hν₀
- `s55` (line 662, in c22): `rcases h with hi | ⟨μ₀, hμ₀⟩` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: now known: hi : R.Inconsistent G; splits into 2 goals: mpr.inl: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)); mpr.inr: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - uses: h
- `s56` (line 663, in c23): `· left …` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: this goal is finished
  - uses: hi, hsub
  - cites: ISRDF.Regime.inconsistent_map, ISRDF.Regime.inconsistent_mono, ISRDF.fixesLV_subst
- `s57` (line 663, in c23): `left` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G)
- `s58` (line 664, in c23): `exact R.inconsistent_mono hsub (R.inconsistent_map (fixesLV_subst V ν₀) hi)` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G)
  - after: this goal is finished
  - uses: hi, hsub
  - cites: ISRDF.Regime.inconsistent_map, ISRDF.Regime.inconsistent_mono, ISRDF.fixesLV_subst
- `s59` (line 665, in c24): `· right …` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: this goal is finished
  - uses: hA, hS, hsub, hx, hμ₀, hν₀
  - cites: ISRDF.Graph.inst_inst, ISRDF.Graph.inst_mono, ISRDF.Regime.clPos_map, ISRDF.Regime.clPos_mono, ISRDF.fixesLV_subst, ISRDF.witness_coordinate
- `s60` (line 665, in c24): `right` (already written; you may leave it out)
  - before: to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: left to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
- `s61` (line 666, in c25): `have hμ' := witness_coordinate R hA hμ₀ (hx hν₀)` (already written; you may leave it out)
  - before: to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: now known: hμ' : (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H
  - uses: hA, hx, hμ₀, hν₀
  - cites: ISRDF.witness_coordinate
- `s62` (line 667, in c26): `obtain ⟨b, hb⟩ := (hS _ hμ').1` (already written; you may leave it out)
  - before: to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: now known: b : Triple (Term Iri Lit Bn); now known: hb : b ∈ S fun b => Term.subst ν₀ (μ₀ b)
  - uses: hS, hμ'
- `s63` (line 668, in c24): `refine ⟨b, Set.mem_biUnion hμ' hb, ?_⟩` (already written; you may leave it out)
  - before: to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))
  - after: left to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G)
  - uses: hb, hμ'
- `s64` (line 669, in c27): `have hb' := (hS _ hμ').2 hb` (already written; you may leave it out)
  - before: to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G)
  - after: now known: hb' : b ∈ Graph.inst (fun b => Term.subst ν₀ (μ₀ b)) H
  - uses: hS, hb, hμ'
- `s65` (line 670, in c24): `rw [← Graph.inst_inst] at hb'` (already written; you may leave it out)
  - before: to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G)
  - after: hb' changes from: b ∈ Graph.inst (fun b => Term.subst ν₀ (μ₀ b)) H to: b ∈ Graph.inst ν₀ (Graph.inst μ₀ H)
  - uses: hb'
  - cites: ISRDF.Graph.inst_inst
- `s66` (line 671, in c28): `have hchain : Graph.inst ν₀ (H.inst μ₀) ⊆ R.clPos (⋃ ν ∈ x, G.inst ν) := calc Graph.inst ν₀ (H.inst μ₀) ⊆ Graph.inst ν₀ (R.clPos G) := Graph.inst_mono _ hμ₀ _ ⊆ R.clPos (G.inst ν₀) := R.clPos_map (fixesLV_subst V ν₀) G _ ⊆ R.clPos (⋃ ν ∈ x…` (already written; you may leave it out)
  - before: to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G)
  - after: now known: hchain : Graph.inst ν₀ (Graph.inst μ₀ H) ⊆ R.clPos (⋃ ν ∈ x, Graph.inst ν G)
  - uses: hsub, hμ₀
  - cites: ISRDF.Graph.inst_mono, ISRDF.Regime.clPos_map, ISRDF.Regime.clPos_mono, ISRDF.fixesLV_subst
- `s67` (line 675, in c24): `exact hchain hb'` (already written; you may leave it out)
  - before: to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G)
  - after: this goal is finished
  - uses: hb', hchain

## Weak points: write a note for the reader

- `C3-anonymous@s14` (step s14): an intermediate fact is introduced without a name; name it so the argument can refer to it
