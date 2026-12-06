# Proof outline

A map of the proof spine as it stands in the Lean sources, for a reader who wants the
argument before the code. It describes how the Lean is organized. It is not the manuscript's
text, and where the manuscript proves a result directly (Lemma 7) the Lean here derives it
from a more general one.

Notation: `G`, `H` are graphs; `N` is the set of names; `V` the vocabulary; `ν_sk` a
Skolemization of `G` over `N` and `σ` the map that undoes it (Lemma 5); `μ(H)` is the
instance of `H` under `μ`. A base is given by a consequence function `Cons` and an
incoherence predicate `inc`; `e` says whether the base explodes.

## The two results

**General theorem** (`ConsBase.general_with`). For a base given by `Cons` and `inc` that
satisfies Containment, introduces no new terms and is invariant under renamings, and for an
admissible `N` (nonempty if the base does not explode):

    ν_sk(G) ⊨ H in the fit models   iff   (e and inc G)  or  Cons(G) simply entails H.

Nothing is assumed monotone.

**Theorem 2** (`closure_regimes`). For a regime `R`:

    G ⊨ H in the models fit for B_R   iff   G is R-inconsistent  or  cl_R(G) simply entails H.

Here `G` is read by Definition 11, not through its Skolemization. Theorem 2 is a corollary
of the general theorem; see the last section.

## The general theorem in five steps

Each step is an equivalence and a lemma of its own. The theorem is their composition, and in
the Lean steps 2 to 5 are literally one rewrite with four lemmas
(`ConsBase.witness_characterization_with`).

| | From | To | Lemma | File |
|---|---|---|---|---|
| 1 | `ν_sk(G) ⊨ H` in every fit model | `ν_sk(G) ⊨ H` in the Herbrand model | `recovery` (Theorem 1) | Semantics |
| 2 | … in the Herbrand model | the base relates `ν_sk(G)` to `⋃ S μ`, for every selection `S` | `Base.herbrand_gEnt_ground_iff` | Semantics |
| 3 | … for every selection | (`e` and `inc ν_sk(G)`) or some `μ(H)` over `N` lies inside `Cons(ν_sk(G))` | `ConsBase.rel_selections_iff` | General |
| 4 | … `Cons(ν_sk(G))`, `inc ν_sk(G)` | … `ν_sk(Cons(G))`, `inc G` | `ConsBase.cons_skolem`, `inc_skolem_iff` | General |
| 5 | some `μ(H)` over `N` lies inside `ν_sk(Cons(G))` | `Cons(G)` simply entails `H` | `SkolemPair.simpleEntails_iff` | Skolem |

**Step 1, recovery.** The Herbrand model is fit. Conversely, a pair of a fit model `M` is
given by a family of instances of the antecedent and a selection of bearers. Pull the
selection back to ground triples; the Herbrand model gives a base implication; `M` is fit, so
it holds in `M`; and its bearers are the pair we started from.

**Step 2, one pair.** A selection is a nonempty part `S μ` of each instance `μ(H)` over `N`
(`Selection`); these are the families of Lemma 3. A ground graph is its own only instance, so
for a ground antecedent the family of instances in Definition 11 disappears. Over the lexicon
the frame of a base is the base relation (`Base.mem_frame_iff`). After this step no frame,
bearer or lexicon is mentioned again.

**Step 3, selections.** The core is a fact about sets
(`exists_subset_iff_forall_selection_meets`):

    some member of a family lies inside C   iff   every selection from the family meets C.

If no member lies inside `C`, select from each member the part outside `C`. This is the only
place where the shape of the succedent content, a power-symjunction, is used. The two extra
cases come from incoherence: a selection that misses `Cons(Γ)` can be related to `Γ` only if
`Γ` is incoherent, and then either by explosion or because the selection is empty, which it
is not when `N` has a name.

**Step 4, renaming.** `ν_sk` is a renaming of `G` and `σ` is a renaming of `ν_sk(G)`.
Invariance under the first gives `ν_sk(Cons(G)) ⊆ Cons(ν_sk(G))`. For the other inclusion, a
consequence `t` of `ν_sk(G)` goes to a consequence `σ(t)` of `G`, and `ν_sk(σ(t)) = t` because
`Cons` introduces no new terms.

**Step 5, Skolemization and simple entailment.** For any `X` over the terms of `G` and `V`:
some instance of `H` over `N` lies inside `ν_sk(X)` iff `X` simply entails `H`. From left to
right apply `σ`, which fixes `H` and undoes the Skolemization of `X`. From right to left
Skolemize the witness; by Lemma 4 (`witness_coordinate'`) the result is an instance mapping
over `N`. This lemma is about graphs alone: no model, base or closure appears in
`Skolem.lean`.

Incoherence (`ConsBase.incoherent_iff_inc_with`) is the same chain with an empty succedent,
where step 3 is trivial.

## Theorem 2 as a corollary

A base is *monotone* here (`ConsBase.InstMonotone`) when `Cons` and `inc` are monotone and
preserved by every instance mapping, including ones that merge terms.

1. **Definition 11 gives the Skolem instance**, for every base and every model
   (`Model.gEnt_inst_of_gEnt`): the family of Definition 11 contains the singleton `{ν_sk}`.
2. **On a monotone base a witness serves every family** (`InstMonotone.gEnt_of_cons`): if
   `Cons(G)` simply entails `H` by `μ₀`, then for any instance `ν₀(G)` in the family,
   `ν₀ ∘ μ₀` is an instance mapping of `H` over `N` (Lemma 4) whose instance lies in
   `Cons(ν₀(G))`, hence in the consequences of the whole family.
3. So on a monotone base the general theorem holds with Definition 11 in antecedent
   position (`InstMonotone.gEnt_def11`, `general_def11`), and the two readings of the
   antecedent agree (`InstMonotone.gEnt_iff_skolem`).
4. A regime is a monotone base with explosion (`Regime.consBase_instMonotone`,
   `Regime.base_eq_baseWith`). This gives Lemma 7 (`witness_characterization`),
   Proposition 2 (`incoherence_recovery`), Theorem 2 (`closure_regimes`) and Corollary 1
   (`simple_entailment_recovery`).

Without monotonicity only item 1 holds. `Examples.E0_def11_vs_skolem` is a base with one
defeasible entry on which Definition 11 denies what the Skolem reading grants.

## What depends on what

    Rdf ── Semantics ── Skolem ── General ── Bridge
            (Thm 1)    (Lemma 4,   (general   (Lemma 7, Prop 2,
                        Lemma 5)    theorem)   Thm 2, Cor 1)
                                      │
                                      └── Entries ── Examples ── Patterns
                                          (Lemma A,
                                           Properties 1, 2)

The nonmonotone bases (`Entries`, `Patterns`) only have to show that they are a `ConsBase`;
the general theorem then applies to them unchanged.
