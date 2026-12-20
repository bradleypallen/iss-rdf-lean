# Blind back-translation

You are given Lean 4 source with every comment and proof removed. You have not been told
what it is meant to say. Do not try to find out: do not open any other file of the
project, its documentation, its history, or the web.

Write, for each declaration listed under "Targets", what it says in plain language.

For each target:

1. State it as a complete sentence or two a mathematician could check, with every
   definition it uses unfolded into words (follow the definitions in `bundle.lean`).
2. List each hypothesis separately, then the conclusion.
3. Say what each quantified variable ranges over, and in what order the quantifiers come.
4. Note anything a reader might not expect: a case that is empty or trivially true, a
   definition that is weaker or stronger than its name suggests, a hypothesis that cannot
   be satisfied, a conclusion that follows without the hypotheses, a default value
   standing in for "undefined" (such as division by zero or subtraction on naturals).

Describe what the Lean says, not what it was probably meant to say. If a name suggests one
thing and the definition says another, report the definition.

Write the result to `proof-collaborator/backtranslations/bt-001/translation.md` with one `## <full declaration name>` section per
target and nothing before the first section. A relative path here is relative to the root
of the Lean project. The file belongs in the same directory as this brief.

## Targets

- `ISRDF.recovery` (theorem), elaborated statement:

  ```lean
  ∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N)
    {G H : ISRDF.Graph Iri Lit Bn},
    G.names ⊆ N → H.names ⊆ N → (ISRDF.FitEnt B G H ↔ B.herbrand.GEnt N G H)
  ```
