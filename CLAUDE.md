# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this repository is

A Lean 4 formalization that must stay in sync with a manuscript kept outside this repository:

* The manuscript — B. P. Allen, *Implication-Space Semantics for RDF* — is in the paper's own
  repository. A draft of 30 September 2026 was tracked here as `manuscript.tex`, with
  `references.bib`, until 2 December 2026; it is in this repository's history up to commit
  `00ca217`.
* `ISRDF/` — a Lean 4 formalization of that manuscript's numbered Definitions, Lemmas, Theorems, Propositions and Corollaries
  and of its nonmonotone extension. The proof spine is five modules (`Rdf.lean`,
  `Semantics.lean`, `Skolem.lean`, `General.lean`, `Bridge.lean`); three more build the
  nonmonotone bases (`Entries.lean`, `Examples.lean`, `Patterns.lean`); and six apply the
  library
  (`StandardPatterns.lean`, `NotCumulative.lean`, `OntologyRelative.lean`, `RhoDf.lean`,
  `RhoDfWellFormed.lean`, `CaseRegimeRhoDf.lean`).

Every Lean declaration is docstring-tagged with the manuscript item it formalizes
(`/-- Definition 5: ... -/`, `/-- **Theorem 1 (Recovery).** ... -/`). The docstrings, and this
file, use the numbering of the draft of 30 September, which numbers each kind of item
separately (Theorem 1, Theorem 2, Lemma 7). `README.md` uses the numbering of the manuscript
as now typeset, where all kinds share one sequence (Theorem 32, Theorem 39, Lemma 37), and
has a table from the one numbering to the other. `README.md` holds the
authoritative note→Lean cross-reference table. **When a definition or a statement changes on
either side, update the other side and the README table.**

The nonmonotone extension is ahead of the manuscript: its items (the general theorem,
Lemma A, Properties 1 and 2, the examples) have **no manuscript numbers yet** and are tagged
by name in the docstrings and in the README table. When the manuscript gains those items,
replace the names with numbers on both sides. `Claude outputs/handoff/` holds the working
notes for that extension (`HANDOFF.md`, `RESULT.md`, check logs); it is not part of the
library.

Only source is tracked: `.lake/` (8.4 GB of Mathlib oleans) is gitignored, so a fresh clone
needs `lake exe cache get && lake build` to reproduce it.

## Build and check

```sh
lake exe cache get          # fetch prebuilt Mathlib oleans (do this before the first build)
lake build                  # build all fourteen modules
lake build ISRDF.Semantics  # build a single module
lake env lean ISRDF/Rdf.lean   # type-check one file directly, full error output
```

`lakefile.toml` and `lake-manifest.json` both pin Mathlib to commit `5ed2965` (tag `v4.34.0`,
Sept 2026), and `lean-toolchain` pins `v4.34.0`. (Do not go back to `v4.34.0-rc2`: its `lake`
crashes on macOS 27, leanprover/lean4#15087.) Do **not** run `lake update` unless deliberately
bumping Mathlib: change the `rev` in `lakefile.toml` first, and expect the update to
invalidate the Mathlib cache and break lemma names.

There is no test suite. The two checks that stand in for one:

```sh
grep -rn 'sorry' ISRDF/                       # must return nothing
printf 'import ISRDF\n#print axioms ISRDF.recovery\n' | lake env lean --stdin
```

The main theorems (`recovery`, `witness_characterization`, `incoherence_recovery`,
`closure_regimes`, `simple_entailment_recovery`, and in the extension `ConsBase.general`,
`ConsBase.incoherent_iff_inc`, `Regime.entries_general`, `Regime.defeat_witness`,
`Regime.incoherence_witness`, `Regime.consBaseOf_cons_union`, and in `Bridge.lean`
`ConsBase.general_with`, `ConsBase.InstMonotone.fitEnt_iff_skolem`,
`ConsBase.InstMonotone.general_def11`, and in the applications
`Regime.ontology_relative`, `RhoDf.rho_recovery`, `RhoDf.rho_recovery_wellFormed`,
`RhoDf.caseRegime_rules`, `RhoDf.cl_rho_iff_cl_case`, `NotCumulative.not_cumulative`,
`StandardPatterns.dmp`, `StandardPatterns.persists`) must depend only on
`propext, Classical.choice, Quot.sound`. `Classical.choice` enters through Mathlib's set
lemmas (`recovery` and `Model.positional` depend on it without using Skolemization) as well
as through `skolemInv` (Lemma 5), which is `noncomputable` by construction.

## Architecture

`ISRDF.lean` is a bare re-export of fourteen modules. Five are the proof spine, in import
order: `Rdf`, `Semantics`, `Skolem`, `General`, `Bridge`. Three build nonmonotone bases on
`General` (`Entries`, `Examples`, `Patterns`). Six apply the library to named systems and
examples (last subsection). `PROOF-OUTLINE.md` is the map of the spine for a human reader.

**`ISRDF/Rdf.lean` (§2) — syntax and entailment regimes.** `Term`/`Triple`/`Graph` over three
abstract carrier types `Iri Lit Bn` (every result is parametric in them; the only
instantiations anywhere are closed examples: `Examples.E0_instance_nat`, and Part C of
`StandardPatterns.lean`, which takes `Iri := ℕ`).
`Graph` is `Set (Triple (Term ..))`. Instance mappings are *total* `Bn → Term`, applied via
`Graph.inst`; `Graph.mapT` is the more general pointwise map used for regime uniformity.
`Regime` bundles a rule set with its range-restriction and uniformity proofs as structure
fields. Closure is the inductive predicate `Cl R X : Option Triple → Prop`, where `none` is
`⊥`; `Regime.clPos` is the `⊥`-free part and `Regime.Inconsistent` is `Cl R X none`.

**`ISRDF/Semantics.lean` (§3) — implication-space semantics, up to Theorem 1.**
Built on `ISpace Br := Set Br × Set Br` with `RSR`, `Role`, `adj`, `adjFam`, `powSymj`.
A `Model` supplies `Obj`, a good-implication set `I`, and `interp : Term → Obj`; the bearer
map `Model.br` is `Triple.map interp`. The file ends with `recovery` (Theorem 1). Just
before it, two subsections give the only doors into a Herbrand model that later proofs use:
`Base.herbrand_gEnt_iff` (graph entailment in a Herbrand model is the base relation on the
pairs of Lemma 3; no frames, bearers or lexicon afterwards) and
`Base.herbrand_gEnt_ground_iff` (for a ground antecedent the family of Definition 11
disappears). `Selection N H S` names the families `S` of Lemma 3.

Three structural points that are easy to get wrong when editing:

1. **Roles are handled by generating sets, not quotients.** `Role I H` is the class of sets
   with the same `RSR`. Lemma 2 (`reduction`) is what licenses checking entailment on a
   generating set; `RSR_adj`/`RSR_union`/`adj_congr` are what make the operations
   well-defined on the equivalence. Any new role operation needs the same treatment.
2. **Two distinct entailment notions, deliberately.** `Model.SentEnt Γ Δ` (Def 7, sets of
   atomic sentences) is what `Model.Fit` quantifies over and what `Model.positional`
   (Prop 1) collapses to a single membership `(brG Γ, brG Δ) ∈ M.I`. `Model.GEnt N G H`
   (Def 10/11 graph contents) is what Theorems 1–2 are about, and it is strictly more
   demanding: `⟦H⟧⁻` is a power-symjunction, so it ranges over every non-empty
   `S ⊆ B(H)` and every instance map. Do not conflate them.
3. **The Herbrand model is `Obj := Term` with `interp = id`**, so `Base.herbrand_br` and
   `Base.herbrand_brG` are `rfl`-level simp lemmas and Def 14's frame is stated directly
   over ground triples. Most proofs in §3.4–3.5 open by `rw [Model.gEnt_iff]` then
   `simp only [Base.herbrand_brG]`.

**`ISRDF/Skolem.lean` — Skolemization, for graphs alone.** No model, base or closure
appears. `Admissible` is Definition 12; `SkolemPair` and `exists_skolemPair` are Lemma 5
(`skolemization` is the note's form of it); `witness_coordinate'` is Lemma 4
(`witness_coordinate` the note's form). The one result later proofs use is
`SkolemPair.simpleEntails_iff`: some instance of `H` over `N` lies in the Skolemization of
`X` iff `X` simply entails `H`, for `X` over the terms of `G` and `V`.

### The proof spine

**There is one proof.** The general theorem (`ConsBase.general_with`, in `General.lean`)
is proved once, and Theorem 2, Lemma 7, Proposition 2 and Corollary 1 are corollaries of
it (in `Bridge.lean`). The chain for the general theorem is five equivalences, each a
lemma of its own:

1. `recovery` (Thm 1): fit models to the Herbrand model.
2. `Base.herbrand_gEnt_ground_iff`: a ground antecedent is one pair, read in the base.
3. `ConsBase.rel_selections_iff`: the base relates `Γ` to every selection from the
   instances of `H` iff (`e` and `inc Γ`) or some instance of `H` lies inside `cons Γ`.
   Its core is `exists_subset_iff_forall_selection_meets`, pure set theory, and the only
   place the power-symjunction shape of the succedent is used.
4. `ConsBase.cons_skolem`, `ConsBase.inc_skolem_iff`: `cons` and `inc` commute with
   Skolemization.
5. `SkolemPair.simpleEntails_iff`: Skolemization and simple entailment.

`ConsBase.witness_characterization_with` is steps 2 to 5 as a single `rw`. For a monotone
base, `InstMonotone.gEnt_of_cons` gives the converse of "Definition 11 gives the Skolem
instance", and the regime results follow.

**`ISRDF/General.lean` — the general theorem.** `ConsBase` is a base given by a consequence
function `cons` and an incoherence predicate `inc`, assumed only to satisfy Containment, no
new terms, and invariance under renamings. `ConsBase.baseWith e` is its base with an
explosion flag (`Δ` meets `cons Γ`, or `inc Γ` and (`e` or `Δ = ∅`)); `ConsBase.base` is
the case without explosion (`baseWith_false`). A graph in antecedent position is read
through its Skolemization `G.inst νsk`. `ConsBase.general_with`,
`incoherent_iff_inc_with` and `witness_characterization_with` are the general theorem,
proved by the chain above; `ConsBase.general` (part T), `ConsBase.incoherent_iff_inc`
(part P) and `ConsBase.general_independent` (part I) are the case `e := False`.

**`ISRDF/Bridge.lean` — monotone bases, and Theorem 2.** `ConsBase.InstMonotone` says
`cons` and `inc` are monotone and preserved by every instance mapping. On such a base a
simple-entailment witness serves every family of instances (`InstMonotone.gEnt_of_cons`),
so the general theorem holds with Definition 11 in antecedent position
(`InstMonotone.gEnt_def11`, `general_def11`, `incoherent_def11`) and the two readings of
the antecedent agree (`InstMonotone.gEnt_iff_skolem`, `fitEnt_iff_skolem`). A regime is
such a base with explosion (`Regime.consBase_instMonotone`, `Regime.base_eq_baseWith`),
which gives `witness_characterization` (Lemma 7), `incoherence_recovery` (Prop 2),
`closure_regimes` (Thm 2), `simple_entailment_recovery` (Cor 1) and
`fitEnt_independent_of_N`. Without `InstMonotone` only one direction of the bridge holds;
`Examples.E0_def11_vs_skolem` shows the other failing.

Structural points for the spine:

9. **The hypothesis on `N` is `e ∨ N.Nonempty`.** With explosion `N` may be empty, which is
   why Theorem 2 has no such hypothesis (point 6); without it `N` must be nonempty.
10. **`InstMonotone` is strictly stronger than the `ConsBase` fields.** `cons_inst` and
    `inc_inst` are invariance under every substitution for blank nodes, including ones
    that merge terms; `ConsBase` assumes invariance under renamings only (point 4). An
    entries base in general does not satisfy `InstMonotone` (`Examples.E0_nonmonotone`).
    Do not add it as a `ConsBase` field.
11. **Do not reintroduce a second proof.** Earlier versions proved the witness
    characterization three times (for regimes, for `ConsBase.base`, for `baseWith e`). If a
    new case is needed, state it as a corollary of `witness_characterization_with` or of
    `InstMonotone.gEnt_def11`. If a proof about a Herbrand model starts to mention
    `Base.frame`, `Lex` or `brG`, use `Base.herbrand_gEnt_iff` instead.

### The nonmonotone bases

Three modules on top of `General.lean`, each importing the previous one. Together with
`General.lean` and `Bridge.lean` they are the nonmonotone extension.

**`ISRDF/Entries.lean` — regimes with defeasible entries.** Two layers. Layer 1:
`DefaultStep` is one round of defaults as an arbitrary function `dstar` of the closure, and
`Regime.consBaseOf` turns a regime plus a step into a `ConsBase`
(`cons X = clPos (clPos X ∪ dstar (clPos X))`). Layer 2: `Entry` and `Entries` are ground
entries `⟨A, c; E⟩`; `Entries.step` is their `DefaultStep` and `Regime.entriesBase` is
Lemma A. Property 2 (`consBaseOf_cons_union`, `consBaseOf_inc_union`) is proved at layer 1;
Property 1 (`defeat_witness`) and its incoherence counterpart (`incoherence_witness`) at
layer 2.

**`ISRDF/Examples.lean` — examples and counterexamples**, in the namespace
`ISRDF.Examples`. `Schema` and `schemaEntries` turn two-variable entry patterns
`X p Y |~ c unless d₁, …` into an `Entries`. On top of that: a nonmonotone instance
(`E0_nonmonotone`), Definition 11 against the Skolem reading (`E0_def11_vs_skolem`), the
failures of Cautious Monotony and Cut (`cautious_monotony_fails`, `cut_fails`), and
redundant blank-node triples not being inert (`redundant_bnode_not_inert`). The schema
layer here is a special case of the pattern layer in `Patterns.lean`; it is kept because
the examples are stated on it.

**`ISRDF/Patterns.lean` — pattern entries and pattern rules.** `PTerm` is a variable, an
IRI constant or a literal constant; `PEntry` has any number of premise patterns, an
optional conclusion, defeater patterns that may use variables not in the premises (read
existentially), and a guard on substitutions. `patternEntries` proves that the ground
instances of well-formed pattern entries (`PEntry.WF`) form an `Entries`, and
`patternRegime` that the ground instances of well-formed pattern rules form a `Regime`.
`PEntry.applies_inst_iff` says when an instance fires: premises matched in `K`, and no
defeater matched in `K` by an extension of the premise bindings. The namespace
`ISRDF.Shapes` instantiates the layer at the shapes of the Wikidata case study
(`typeEntry`, `excEntry`, `contempEntry`, `caseRegime`, `caseBase`).

Structural points for the extension:

4. **Invariance is under renamings, not under arbitrary maps fixing `L ∪ V`.**
   `Renames V ρ X` says `ρ` is undone on the terms of `X` by another map fixing `L ∪ V`.
   `Regime.uniform` closes under all such maps, which is right for rules and wrong for
   entries: defeat is not preserved by maps that merge terms. For the same reason
   `Regime.mapT_clPos` (equality) needs `Renames`, while `clPos_map` (inclusion) does not.
5. **`cons` is not assumed monotone, and `dstar` is not monotone.** In `cons_map` you cannot
   pass from `dstar (mapT ρ K)` to `dstar` of a superset; go through the equality
   `mapT_clPos`. Monotonicity lemmas (`clPos_mono`) apply to the closure only.
6. **`N.Nonempty` is a hypothesis of the general theorem** and has no counterpart in
   Theorem 2: without explosion, an empty `N` and a succedent with blank nodes leave the
   succedent family empty.
7. **Defaults are drawn in one pooled round.** Entries never see each other's conclusions,
   so `cons` is not idempotent and Cut fails even with no defeaters (`cut_fails`). Do not
   "fix" this by iterating `dstar`; it is the definition.
8. **Pattern well-formedness is four conditions, and guards are the delicate one.** IRI
   constants of premises and defeaters lie in `V`; each conclusion term occurs in the
   premises or is an IRI in `V`; the guard's projection onto the premise variables is
   `GuardInvariant`. A new guard form needs an invariance proof: comparisons of literal
   values and `X ≠ Y` on premise variables are invariant, a test for a blank node or for a
   particular IRI outside `V` is not (`not_guardInvariant_isBnode`). Pattern rules cannot
   carry `X ≠ Y` at all, because `Regime.uniform` closes under maps that merge terms.

### Applications

Six modules that add no machinery to the core: each takes the library as it stands and
checks a named system or claim against it. All add declarations only. They do not form a
chain; the imports are:

```
OntologyRelative  ← Bridge
StandardPatterns  ← Patterns
NotCumulative     ← Patterns, Bridge
RhoDf             ← Patterns, OntologyRelative
RhoDfWellFormed   ← RhoDf
CaseRegimeRhoDf   ← RhoDf
```

**`ISRDF/OntologyRelative.lean` — a regime with an ontology held fixed.**
`Regime.withOntology` is `R_O = R ∪ {⟨∅, t⟩ | t ∈ O}` for a graph `O` all of whose terms are
IRIs (`Graph.IriOnly`), as a `Regime` over `V ∪ O.iris`. `clPos_withOntology` and
`inconsistent_withOntology` are the closure equation `cl_{R_O}(X) = cl_R(X ∪ O)`;
`Regime.ontology_relative` is the corollary of Theorem 2 and
`ontology_relative_incoherent` its counterpart from Proposition 2. Its declarations are in
the namespaces `ISRDF` and `ISRDF.Regime`; the file has no namespace of its own.

**`ISRDF/StandardPatterns.lean` — the standard patterns of nonmonotonic reasoning**, in
the namespace `ISRDF.StandardPatterns`; the patterns are those of Pelletier and Asher
(1997), section 3.1. Part A holds for every regime and every set of entries: defeasible
modus ponens (`dmp`), a default conclusion is withdrawn only by a listed defeater
(`persists`), and `Cons` is closed under the regime (`cons_closed`, `cons_rule`). Part B is
a family of entry sets over the empty regime: `Spec` is a set of class defaults
(`x type A` gives `x type B` unless `x type T` for a listed `T`) and clashes, built with
`patternEntries`; `mem_cons_iff` and `inc_iff` compute `Cons` and incoherence for it.
Part C works each pattern as a closed instance with IRIs in `ℕ` (`c1_dmp` through
`c7_charlie_incoherent`: defeat, the Nixon diamond, no chaining, the Penguin Principle with
and without a listed defeater, independence).

**`ISRDF/NotCumulative.lean` — lost incoherence against cumulative relations**, in the
namespace `ISRDF.NotCumulative`. Part A is the derivation, with no logic in it
(`bot_persists`), and its two instances: for formulas (`klm_false_persists`, the lemma of
Kraus, Lehmann and Magidor) and for set relations (`incoherence_persists`, with `RWBot`
and `CautiousMono` defined locally). Part B applies it to `ConsBase.baseWith e`:
`not_cumulative` says a base with lost incoherence does not have both rules;
`explosion_cm_fails` and `no_explosion_dichotomy` say which fails with explosion and which
without. Part C is the library's own example, `Shapes.typeBase`.

**`ISRDF/RhoDf.lean` — the ρdf rules as a regime**, in the namespace `ISRDF.RhoDf`.
`Vocab` is the five keywords (`sp`, `sc`, `type`, `dom`, `range`) as IRIs. `RuleId` names
23 Horn rules transcribing rules (2) to (7) of Muñoz, Pérez and Gutierrez (2009), Table 1;
`rule` gives each as a `PRule` and `rule_wf` its well-formedness. `rhoRegime` is all of
them and `mrdfRegime` rules (2), (3) and (4) only, both by `patternRegime`. `rho_recovery`
and `mrdf_recovery` are Theorem 2 for them; `rho_ontology_recovery` and
`mrdf_ontology_recovery` add a fixed schema through `OntologyRelative.lean`.

**`ISRDF/RhoDfWellFormed.lean` — generalized instances against the paper's instances.**
The ρdf paper instantiates a rule only where every triple has a URI as predicate;
`rhoRegime` takes every instance. `WCl` is the closure under the paper's instances.
`wcl_of_mem_clPos` and `mem_clPos_of_wcl` show the two closures have the same triples with
an IRI as predicate, on a graph whose predicates are IRIs (`IriPred`);
`simpleEntails_clPos_iff_wcl` and `rho_recovery_wellFormed` restate Theorem 2 with the
paper's closure.

**`ISRDF/CaseRegimeRhoDf.lean` — the case study's regime against rules (3a) and (3b).**
`caseRegime_rules`: with `ins` as `type` and `sub` as `sc`, the rules of
`Shapes.caseRegime` are exactly the ground instances of `RhoDf.rule` at `r3a` and `r3b`.
`cl_rho_of_cl_case` is the inclusion of closures; `cl_rho_iff_cl_case` is the converse on a
graph with no `sp`, `dom` or `range` predicate (`NoSchemaPred`), up to triples `a sp a` and
`a sc a`.

Structural points for the applications:

12. **A regime's `V` is a set of IRIs, so an ontology has no literals.** A rule `⟨∅, t⟩`
    passes range restriction only if every term of `t` is an IRI in the vocabulary. Hence
    `Graph.IriOnly`, and hence `withOntology` is a regime over the larger vocabulary
    `V ∪ O.iris`: admissibility in `ontology_relative` is for that vocabulary, not for `V`.
13. **The ρdf transcription is not checked against the paper.** What is proved is that the
    rules as written in `RhoDf.rule` form a regime, and what follows. That the table is
    transcribed correctly, and the paper's own theorems relating the rules to RDFS
    entailment, are cited and not formalized. Three deliberate differences from the table
    are listed in the header of `RhoDf.lean` (two-conclusion rules split, keyword schemas
    expanded, generalized instances). Do not edit `rule` without rechecking all three
    `RhoDf` files: `RhoDfWellFormed.lean` and `CaseRegimeRhoDf.lean` unfold it by `simp`.
14. **`WCl` is an inductive closure, not a `Regime`.** `Regime.uniform` closes a rule set
    under every map fixing `L ∪ V`, and such a map can send an IRI predicate to a blank
    node, so the instances with IRI predicates only are not closed under it. (This is the
    reason for the design, not a statement proved in Lean.) Do not try to restrict
    `rhoRegime` to them; the comparison in `RhoDfWellFormed.lean` is the substitute, and
    it needs the hypothesis that the graph's predicates are IRIs.
15. **The comparison with the case study needs two hypotheses and holds up to reflexive
    triples.** `cl_rho_iff_cl_case` assumes the five keywords are distinct
    (`Function.Injective voc.kw`) and `NoSchemaPred`, and the full rule set still adds
    `a sp a` and `a sc a`. Neither hypothesis is checked for the case study's actual graph.
16. **`RWBot` and `CautiousMono` are stated for relations on sets of sentences**, with `⊥`
    as the empty succedent, and are local to `NotCumulative.lean`. They are not the base's
    own structural properties in `Semantics.lean` (`Regime.base_mono_left`, `base_cut`).

## Conventions in the Lean sources

* `set_option autoImplicit false` at the top of every file — declare every variable.
* Finiteness is dropped throughout: graphs and the name set `N` are arbitrary `Set`s. No
  proof needs finiteness. Do not reintroduce `Finset`.
* `Admissible N G H V` (Def 12) is the standing hypothesis from `Skolem.lean` onward,
  chiefly for its `skolem` field. `recovery` deliberately needs *less* — only `G.names ⊆ N`
  and `H.names ⊆ N` — because Skolemization is not used until Lemma 5. Keep it that way.
* Prefer following the existing style: explicit `rintro`/`obtain` destructuring,
  `simp only [...]` with named lemmas over bare `simp`, `calc` for subset chains.

## Known gaps

Corollaries 2–3 of the manuscript (RDFS, OWL 2 RL) are **not** formalized. They are
instantiations of Theorem 2 at concrete rule tables; formalizing them means encoding those
tables, and for Cor. 2 also depends on an external completeness result
(Hayes & Patel-Schneider App. A / ter Horst Thm 4.12). `RhoDf.lean` encodes one such
table, that of ρdf, and proves Theorem 2 at it; it does not check the transcription against
the paper or formalize the paper's theorems relating the rules to RDFS entailment
(structural point 13), so Corollary 2 itself remains unformalized.

In the applications, not formalized: an ontology containing literals (structural point
12); and whether the graph of the case study satisfies the hypotheses of
`cl_rho_iff_cl_case`.

In the nonmonotone extension, not formalized:

* Necessity of the pattern well-formedness conditions. `patternEntries` proves they are
  sufficient; that each is needed is argued on paper only.
* Guards on pattern rules.
* A fit-models version of part (P): `incoherent_iff_inc` is stated in the Herbrand model,
  as Proposition 2 is.
* The manuscript has no text yet for any item of the extension.
