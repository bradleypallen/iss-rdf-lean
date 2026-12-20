# Lean 4 formalization of implication-space semantics for RDF

Formalizes B. P. Allen, *Implication-Space Semantics for RDF* (manuscript of 14 November 2026),
in Lean 4 (v4.34.0) against Mathlib commit `5ed2965` (tag `v4.34.0`, Sept 2026). All fourteen files compile with
no `sorry`; the main theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

Build: `lake exe cache get && lake build`. `lakefile.toml` and `lake-manifest.json` both pin
Mathlib to commit `5ed2965`; do not run `lake update`, which would move Mathlib and break
lemma names.

## Where each result lives

Numbers are those of the manuscript as typeset in the TGDK journal class (version of
14 November 2026), where definitions, remarks, conventions, lemmas, propositions, theorems
and corollaries share one sequence. Earlier versions of this file numbered each kind
separately, and the docstrings in the Lean files and some Lean names (`def11` in
`E0_def11_vs_skolem` and `general_def11`) still do. The two correspond as follows.

| Numbered by kind | In the manuscript |
|---|---|
| Definitions 1 to 15 | Definitions 1, 4, 6, 9, 12, 13, 14, 18, 21, 23, 24, 26, 28, 30, 31 |
| Lemmas 1 to 7 | Lemmas 8, 16, 27, 33, 34, 36, 37 |
| Propositions 1 and 2 | Propositions 17 and 38 |
| Theorems 1 and 2 | Theorems 32 and 39 |
| Corollaries 1 to 3 | Corollaries 40, 41, 42 |

Items named Lemma A, Property 1 and 2, Examples 1 to 3 and the general theorem are not in
that manuscript; they keep their own names.

| Note | Lean | File |
|---|---|---|
| Def 1 and 4 (terms, triples, graphs, instances) | `Term`, `Triple`, `Graph`, `Graph.inst` | Rdf.lean |
| Def 6 (simple entailment) | `SimpleEntails` | Rdf.lean |
| Lemma 8 (Conservativity) | `simpleEntails_iff_std` | Rdf.lean |
| Def 9 (regime, closure, R-entailment) | `Regime`, `Cl`, `Regime.clPos`, `Regime.Inconsistent`, `Regime.Entails` | Rdf.lean |
| Lemma 36 (uniformity of closure) | `Regime.cl_map`, `Regime.clPos_map`, `Regime.inconsistent_map`, `Regime.terms_clPos_subset`, `Regime.bnodes_clPos_subset` | Rdf.lean |
| Def 12–13 (implication space, RSR, roles, ⊔, ⊓, ∇) | `ISpace`, `RSR`, `Role`, `adj`, `adjFam`, `powSymj` | Semantics.lean |
| Lemma 16 (Reduction) | `reduction` | Semantics.lean |
| well-definedness of ⊓ and of binary ⊔ in its left argument (not yet shown for family ⊔ `adjFam` or ∇ `powSymj`) | `RSR_adj`, `RSR_union`, `adj_congr` | Semantics.lean |
| Def 14 (content entailment, models) | `CEnt`, `Model`, `Model.SentEnt`, `Model.GEnt` | Semantics.lean |
| Prop 17 (Positional criterion) | `Model.positional` | Semantics.lean |
| Def 18 (canonical frame) | `IC` | Semantics.lean |
| Def 21 (triples as bearers) | `Model.br`, `Model.brG` | Semantics.lean |
| Def 23–24 (contents of graphs) | `Model.groundPos/groundNeg`, `Model.pos/neg` | Semantics.lean |
| Lemma 27 (Shapes) | `Model.mem_pos_iff`, `Model.mem_neg_iff`, `Model.mem_pairs_iff` | Semantics.lean |
| Def 26 (admissible fragment) | `Admissible` | Skolem.lean |
| Def 28 (base, fitness, B_C, B_R) | `Base`, `Model.Fit`, `canonicalBase`, `Regime.base` | Semantics.lean |
| B_R structural (monotone, Cut, explosive) | `Regime.base_mono_left/right`, `Regime.base_cut`, `Regime.base_explosive` | Semantics.lean |
| Def 30–31 (induced frame, Herbrand model) | `Base.frame`, `Base.herbrand`, `Base.herbrand_fit` | Semantics.lean |
| **Theorem 32 (Recovery)** | `recovery` | Semantics.lean |
| A Herbrand model read through its base: over the lexicon the frame is the base relation, so graph entailment is the base relation on the pairs of Lemma 27 | `Base.mem_frame_iff`, `Base.ext_rel`, `Selection`, `Selection.subset_lex`, `Graph.biUnion_inst_subset_lex`, `Base.herbrand_gEnt_iff`, `Base.herbrand_incoherent_iff` | Semantics.lean |
| Bearers of unions and of pulled-back selections (used by Theorem 32) | `Model.brG_biUnion`, `Model.brG_sep` | Semantics.lean |
| Lemma 33 (Witness coordinate); the same for any `X` over the terms of `G` and `V` | `witness_coordinate`, `witness_coordinate'` | Skolem.lean |
| Lemma 34 (Skolemization); the same with both round trips | `skolemization`, `skolemInv`, `SkolemPair`, `exists_skolemPair`, `SkolemPair.back`, `SkolemPair.unskolem_inst`, `SkolemPair.subst_unskolem`, `Admissible.inst_ground` | Skolem.lean |
| **Lemma 37 (Witness characterization)** | `witness_characterization` | Bridge.lean |
| **Prop 38 (Incoherence recovery)** | `incoherence_recovery` | Bridge.lean |
| **Theorem 39 (Closure regimes)** | `closure_regimes`, `fitEnt_independent_of_N` | Bridge.lean |
| Corollary 40 (Simple RDF entailment) | `simple_entailment_recovery`, `simple_entailment_recovery_std` | Bridge.lean |
| Renaming of a graph over `V` | `Renames`, `Renames.of_terms_subset` | General.lean, Entries.lean |
| Base given by `Cons` and incoherence (Containment, no new terms, invariance under renamings; prime by construction) | `ConsBase`, `ConsBase.base`, `ConsBase.mem_frame_iff` | General.lean |
| General theorem in the Herbrand model (counterpart of Lemma 37; needs `N` nonempty) | `ConsBase.witness_characterization` | General.lean |
| **General theorem, part (P)** (counterpart of Prop 38) | `ConsBase.incoherent_iff_inc` | General.lean |
| **General theorem, part (T)** | `ConsBase.general` | General.lean |
| **General theorem, part (I)** | `ConsBase.general_independent`, `ConsBase.incoherent_independent` | General.lean |
| Regime as a `ConsBase` | `Regime.consBase` | General.lean |
| Lemma 36 with equality, for renamings | `Regime.mapT_clPos`, `Regime.renames_clPos` | Entries.lean |
| One round of defaults over a regime (abstract) | `DefaultStep`, `DefaultStep.empty`, `Regime.consBaseOf`, `Regime.consBaseOf_empty_cons`, `Regime.consBaseOf_empty_inc` | Entries.lean |
| Entries `⟨A, c; E⟩`, application, `D*`, incompatibility | `Entry`, `Entry.Applies`, `Entries`, `Entries.dstar`, `Entries.Incompat`, `Entries.applies_map`, `Entries.step` | Entries.lean |
| **Lemma A** (the entries base satisfies the hypotheses of the general theorem) | `Regime.entriesBase`, `Regime.entriesBase_cons`, `Regime.entriesBase_inc` | Entries.lean |
| General theorem at the entries base, parts (T) and (P) | `Regime.entries_general`, `Regime.entries_incoherent_iff` | Entries.lean |
| **Property 1 (Defeat witness)** | `Regime.defeat_witness` | Entries.lean |
| **Property 2 (Materialization)** | `Regime.consBaseOf_cons_union`, `Regime.consBaseOf_inc_union`, `Regime.clPos_union_of_subset`, `Regime.inconsistent_union_iff` | Entries.lean |
| **Property 1, counterpart for incoherence (Lost incoherence)** | `Regime.incoherence_witness` | Entries.lean |
| Two-variable entry schemas `X p Y \|~ c unless d₁, …` and their ground instances as an `Entries` | `Slot`, `Schema`, `Schema.Over`, `Schema.inst`, `schemaEntries`, `schemaBase`, `mem_cons_schema` | Examples.lean |
| Example 1: the entry set `X p Y \|~ X q X unless X p X` | `s0`, `E0`, `E0base`, `mem_cons_E0` | Examples.lean |
| **Example 1a (Nonmonotone)** | `E0_nonmonotone` | Examples.lean |
| **Example 1b (Definition 24 against the Skolem reading)** | `E0_def11_vs_skolem`, `E0_skolem_side`, `E0_def11_side_fails` | Examples.lean |
| Example 1b, hypotheses satisfiable; one closed instance | `E0_admissible`, `E0_def11_vs_skolem_exists`, `E0_instance_nat` | Examples.lean |
| **Example 3 (Cautious Monotony fails)**, entry `X p Y \|~ X q Y unless X q X` | `cautious_monotony_fails`, `cautious_monotony_fails_rel` | Examples.lean |
| **Example 3 (Cut fails)**, entries `X p Y \|~ X q Y`, `X q Y \|~ X r Y` | `cut_fails`, `cut_fails_rel` | Examples.lean |
| Single conclusions: the base relation is membership in `Cons` | `rel_singleton` | Examples.lean |
| **Example 2 (Redundant blank-node triples are not inert)**, entry `X p Y \|~ Y q Y unless Y p Y` | `redundant_bnode_not_inert`, `sInert`, `InertBase`, `mem_cons_Inert` | Examples.lean |
| Pattern terms, triple patterns, instantiation | `PTerm`, `PTerm.eval`, `PTerm.Const`, `PTriple`, `PGraph`, `PGraph.inst`, `PGraph.vars`, `PGraph.Over`, `PGraph.mapT_inst`, `PGraph.inst_congr` | Patterns.lean |
| Pattern entries `⟨A, c; E⟩` with a guard; ground instances; well-formedness | `PEntry`, `PEntry.inst`, `PEntry.WF`, `ConclOK`, `PEntry.applies_inst_iff` | Patterns.lean |
| **Pattern entries form an `Entries`** | `patternEntries`, `mem_patternEntries` | Patterns.lean |
| Invariant guards: closure under ∧, ∨, projection; literal comparisons; literal view; `X ≠ Y`; `X ≠ k` | `GuardInvariant`, `projGuard`, `GuardInvariant.and`, `GuardInvariant.or`, `GuardInvariant.mono`, `GuardInvariant.proj`, `litGuard`, `guardInvariant_lit`, `Term.litView`, `guardInvariant_litView`, `neGuard`, `guardInvariant_ne`, `neConstGuard`, `guardInvariant_neConst` | Patterns.lean |
| A blank-node test is not an invariant guard | `not_guardInvariant_isBnode` | Patterns.lean |
| **Pattern rules form a `Regime`** | `PRule`, `PRule.inst`, `PRule.WF`, `patternRegime` | Patterns.lean |
| Entries base over the empty regime | `emptyRegime_entriesBase_cons`, `emptyRegime_entriesBase_inc` | Patterns.lean |
| Shape (a): incompatibility with several defeaters; lost incoherence | `Shapes.typeEntry`, `Shapes.typeEntry_wf`, `Shapes.type_incoherence_lost` | Patterns.lean |
| Shape (b): defeater with an existential variable; a concrete defeat | `Shapes.excEntry`, `Shapes.excEntry_wf`, `Shapes.exc_defeat` | Patterns.lean |
| Shape (c): several premises with a literal guard | `Shapes.contempEntry`, `Shapes.contempEntry_wf`, `Shapes.contemp_inc_iff` | Patterns.lean |
| The case-study regime (two rules) and its base | `Shapes.subTransRule`, `Shapes.instUpRule`, `Shapes.caseRegime`, `Shapes.caseBase` | Patterns.lean |
| A ground antecedent is one pair (Definition 24 reduces to Definition 23) | `IMap_of_ground`, `Model.biUnion_inst_of_ground`, `Model.gEnt_ground_iff`, `Model.incoherent_ground_iff`, `Base.herbrand_gEnt_ground_iff`, `Base.herbrand_incoherent_ground_iff` | Semantics.lean |
| Definition 24 gives the Skolem reading, in every model and for every base | `Model.gEnt_inst_of_gEnt`, `Model.incoherent_inst_of_incoherent`, `fitEnt_inst_of_fitEnt` | Semantics.lean |
| Base given by `Cons` and incoherence, with an explosion flag `e`; `e := False` is `ConsBase.base` | `ConsBase.baseWith`, `ConsBase.baseWith_false`, `ConsBase.baseWith_rel_empty` | General.lean |
| **Skolemization and simple entailment**: an instance of `H` over `N` lies in the Skolemization of `X` iff `X` simply entails `H` | `SkolemPair.simpleEntails_iff` | Skolem.lean |
| **Selections**: some member of a family lies inside `C` iff every selection from the family meets `C`; the base on selections | `exists_subset_iff_forall_selection_meets`, `ConsBase.rel_selections_iff` | General.lean |
| **Consequence and incoherence commute with Skolemization** | `ConsBase.cons_skolem`, `ConsBase.inc_skolem_iff`, `SkolemPair.renames_skolem`, `SkolemPair.renames_unskolem` | General.lean |
| **General theorem with or without explosion**, parts (T) and (P) and the Herbrand form (needs `e ∨ N.Nonempty`) | `ConsBase.general_with`, `ConsBase.incoherent_iff_inc_with`, `ConsBase.witness_characterization_with` | General.lean |
| Base monotone and invariant under instance mappings | `ConsBase.InstMonotone`, `Regime.consBase_instMonotone` | Bridge.lean |
| "If" halves of Lemma 37 and Prop 38 on such a base (no Skolemization, no condition on `N`) | `ConsBase.InstMonotone.gEnt_of_cons`, `ConsBase.InstMonotone.incoherent_of_inc` | Bridge.lean |
| **The bridge**: on such a base, Definition 24 and the Skolem reading of the antecedent agree | `ConsBase.InstMonotone.gEnt_iff_skolem`, `ConsBase.InstMonotone.incoherent_iff_skolem`, `ConsBase.InstMonotone.fitEnt_iff_skolem` | Bridge.lean |
| General theorem with Definition 24 in antecedent position, on such a base | `ConsBase.InstMonotone.gEnt_def11`, `ConsBase.InstMonotone.general_def11`, `ConsBase.InstMonotone.incoherent_def11` | Bridge.lean |
| `B_R` is the exploding base of `cl_R` and `R`-inconsistency; the bridge over `B_R` on every graph, and against the non-exploding base on `R`-consistent graphs | `Regime.base_eq_baseWith`, `Regime.fitEnt_iff_skolem`, `Regime.fitEnt_skolem_iff`, `Regime.mem_frame_iff` | Bridge.lean |
| Defeasible modus ponens; a default conclusion is withdrawn only by a listed defeater; `Cons` is closed under the regime | `StandardPatterns.dmp`, `StandardPatterns.persists`, `StandardPatterns.persists_of_no_defeaters`, `StandardPatterns.not_applies_of_defeater`, `StandardPatterns.cons_closed`, `StandardPatterns.cons_rule`, `StandardPatterns.rel_singleton_iff` | StandardPatterns.lean |
| Class defaults and clashes over the empty regime, with `Cons` and incoherence computed | `StandardPatterns.Spec`, `StandardPatterns.Spec.base`, `StandardPatterns.mem_cons_iff`, `StandardPatterns.inc_iff` | StandardPatterns.lean |
| **The standard patterns** (Pelletier and Asher 1997, section 3.1) as closed instances: defeasible modus ponens and its defeat, Nixon diamond and its extension, Penguin and Weak Penguin, the two independence patterns | `StandardPatterns.c1_dmp`, `c2_conflict_located`, `c2_listed_defeater`, `c3_nixon`, `c4_no_chaining`, `c5_penguin_no_specificity`, `c5_penguin_listed`, `c5_weak_penguin`, `c6_fido`, `c7_charlie`, `c7_charlie_incoherent` | StandardPatterns.lean |
| Right Weakening from ⊥ and Cautious Monotony carry incoherence to every extension by a consequence (abstract form, formulas, sets) | `NotCumulative.bot_persists`, `NotCumulative.klm_false_persists`, `NotCumulative.incoherence_persists`, `NotCumulative.incoherence_persists_list`, `NotCumulative.not_both_of_lost_incoherence` | NotCumulative.lean |
| **A base with lost incoherence is not cumulative**; which rule fails with explosion and which without | `NotCumulative.not_cumulative`, `NotCumulative.explosion_rwBot`, `NotCumulative.explosion_cm_fails`, `NotCumulative.no_explosion_dichotomy`, `NotCumulative.coherent_not_subset_closed` | NotCumulative.lean |
| The same at shape (a): with explosion Cautious Monotony fails; without it Right Weakening from ⊥ fails and Cautious Monotony holds | `NotCumulative.typeBase_not_cumulative`, `NotCumulative.typeBase_explosion_cm_fails`, `NotCumulative.typeBase_no_explosion_rw_fails`, `NotCumulative.typeBase_no_explosion_cm_holds` | NotCumulative.lean |
| The regime `R_O = R ∪ {⟨∅, t⟩ : t ∈ O}` for an ontology `O` all of whose terms are IRIs, as a regime over `V` and the IRIs of `O`; its closure of `X` is the closure under `R` of `X ∪ O` | `Graph.iris`, `Graph.IriOnly`, `Regime.withOntology`, `Regime.cl_withOntology`, `Regime.clPos_withOntology`, `Regime.inconsistent_withOntology` | OntologyRelative.lean |
| **Corollary 43 (Ontology-relative regimes)**, for an ontology without literals, from Theorem 39; its counterpart for incoherence, from Prop 38 | `Regime.ontology_relative`, `Regime.ontology_relative_incoherent` | OntologyRelative.lean |
| The rules (2) to (7) of ρdf (Muñoz, Pérez and Gutierrez 2009, Table 1) as 23 pattern rules, each well-formed; none concludes ⊥ | `RhoDf.Vocab`, `RhoDf.Vocab.In`, `RhoDf.RuleId`, `RhoDf.rule`, `RhoDf.rule_wf`, `RhoDf.rule_concl_ne_none`, `RhoDf.patternRegime_not_inconsistent` | RhoDf.lean |
| **The ρdf rules form a `Regime`**: rules (2) to (7), and rules (2), (3) and (4) alone; no graph is inconsistent under either | `RhoDf.rhoRegime`, `RhoDf.mrdfRegime`, `RhoDf.rho_not_inconsistent`, `RhoDf.mrdf_not_inconsistent` | RhoDf.lean |
| **Theorem 39 for the ρdf rules**, and the same with a schema held fixed, by the ontology-relative corollary | `RhoDf.rho_recovery`, `RhoDf.mrdf_recovery`, `RhoDf.rho_ontology_recovery`, `RhoDf.mrdf_ontology_recovery` | RhoDf.lean |
| Two checks that the transcribed rules fire: rule (3b), and rule (2b) with a variable as predicate | `RhoDf.mrdf_sc_type`, `RhoDf.mrdf_sp_inherit` | RhoDf.lean |
| The closure under the instances of rules (2) to (7) all of whose triples have an IRI as predicate (the instances the ρdf paper allows), with each rule as a closure property | `RhoDf.IriPred`, `RhoDf.WCl`, `RhoDf.w2a` to `RhoDf.w7bTy` | RhoDfWellFormed.lean |
| **The generalized closure adds no triple with an IRI as predicate**, on a graph whose predicates are IRIs; the converse inclusion | `RhoDf.Inv`, `RhoDf.inv_of_cl`, `RhoDf.wcl_of_mem_clPos`, `RhoDf.mem_clPos_of_wcl` | RhoDfWellFormed.lean |
| **The two closures simply entail the same graphs whose predicates are IRIs**; Theorem 39 for the ρdf rules with the paper's closure | `RhoDf.iriPred_inst`, `RhoDf.simpleEntails_clPos_iff_wcl`, `RhoDf.rho_recovery_wellFormed` | RhoDfWellFormed.lean |
| **The regime of the case study is rules (3a) and (3b) of ρdf**: with `ins` as `type` and `sub` as `sc`, the rules of `Shapes.caseRegime` are the ground instances of those two rules as transcribed in `RhoDf.rule` | `RhoDf.subTrans_inst_eq`, `RhoDf.instUp_inst_eq`, `RhoDf.r3a_inst_eq`, `RhoDf.r3b_inst_eq`, `RhoDf.caseRegime_rules` | CaseRegimeRhoDf.lean |
| The closure under the case study's regime lies inside the closure under rules (2) to (7) | `RhoDf.cl_mono_rules`, `RhoDf.caseOf`, `RhoDf.cl_rho_of_cl_case` | CaseRegimeRhoDf.lean |
| **On a graph with no triple whose predicate is `sp`, `dom` or `range`, rules (2) to (7) add only triples `a sp a` and `a sc a`** to that closure, the five keywords being distinct; so the two closures have the same `type` triples and the same `sc` triples between different terms | `RhoDf.NoSchemaPred`, `RhoDf.CInv`, `RhoDf.cinv_of_cl_rho`, `RhoDf.case_or_refl_of_cl_rho`, `RhoDf.cl_rho_iff_cl_case`, `RhoDf.cl_rho_type_iff`, `RhoDf.cl_rho_sc_iff` | CaseRegimeRhoDf.lean |

Not formalized: Corollaries 41–42 (RDFS, OWL 2 RL). They are instantiations of Theorem 39
at concrete rule tables and would require encoding those tables (and, for Cor. 41, the
appeal to Hayes & Patel-Schneider App. A / ter Horst Thm 4.12, which is external).
`RhoDf.lean` encodes one such table, that of ρdf. It shows that the rules as transcribed
form a regime. It does not check the transcription against the paper's table, and it does
not formalize that paper's theorems relating the rules to RDFS entailment. The paper
instantiates a rule only where every triple is well formed, which for that paper means a
URI as predicate; the library takes every instance over generalized triples.
`RhoDfWellFormed.lean` shows that on graphs whose predicates are IRIs the two closures
simply entail the same graphs.
`CaseRegimeRhoDf.lean` compares two transcriptions in this library, the regime of the
case study and rules (3a) and (3b) of `RhoDf.rule`. It does not check either against its
source, and it says nothing about the defaults of the case study.

## Modelling decisions that differ from the note

* **Finiteness dropped.** Graphs are `Set`s and `N` is any set of names. No proof needs
  finiteness; the note uses it only so that the role operations are finitary.
* **Closure as an inductive predicate.** `Cl R X c` with `c : Option Triple`; `none` is ⊥.
  `Regime.clPos` is `cl_R(X) \ {⊥}`. Regimes are arbitrary sets of rules with range
  restriction and uniformity as structure fields (no schemas / decidability).
* **Roles via generating sets.** A "role" is carried by a generating set `H ⊆ S`;
  `Role I H` is the class of generating sets with the same `RSR`. Lemma 16 (`reduction`)
  justifies checking entailment on generating sets; `RSR_adj`/`RSR_union` show the
  operations respect the equivalence. Definition 23's ground contents are entered by
  their generating pairs (`groundPos`, `groundNeg`), which the note states immediately
  after Def 23; Def 24 is built from these with `powSymj`/`adjFam`, and Lemma 27 is proved.
* **Two entailment notions**, as in the note but made explicit: `Model.SentEnt Γ Δ`
  (Def 14 on *sets of atomic sentences*; what fitness quantifies over; Prop 17 applies) and
  `Model.GEnt N G H` (Def 23/24 graph contents; what Theorems 32 and 39 are about). The
  difference matters: `⟦H⟧⁻` is a power-symjunction, so `GEnt` for a ground `H` checks
  every non-empty `S ⊆ B(H)`, whereas `SentEnt` checks only `⟨B Γ, B Δ⟩`.
* **Herbrand model.** `Obj := Term`, interpretation the identity, so the bearer map is
  the identity and Def 30's frame is stated directly over ground triples.
* **Theorem 32 hypotheses.** `recovery` needs only `names(G) ⊆ N` and `names(H) ⊆ N`,
  not full admissibility — Skolemization is only used from Lemma 34 onward.
* `Model.Incoherent` (Prop 38) is `CEnt` against the generating set `{⟨∅,∅⟩}`, which is
  `adjFam` over the empty family (`adjFam_empty`).
