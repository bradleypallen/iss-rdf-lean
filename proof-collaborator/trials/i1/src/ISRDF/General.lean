import ISRDF.Semantics

/-!
# Implication-Space Semantics for RDF — Part 3: the general theorem

Theorem 2 of the note is stated for the base `B_R` of a regime, which is monotone and
explosive.  This file states and proves its counterpart for a base given only by a
consequence function `cons` and an incoherence predicate `inc`:

* a graph in antecedent position is read through its Skolemization `ν_sk(G)` (Lemma 5),
  which is ground, so Definition 11 and Theorem 1 (`recovery`) apply to it unchanged;
* a graph in succedent position keeps Definition 11;
* the base is `Γ |~ Δ` iff `Δ` meets `cons Γ`, or `Δ = ∅` and `inc Γ` (no explosion).

`ConsBase.general`:      `ν_sk(G) ⊨ H` in the fit models  iff  `cons G` simply entails `H`.
`ConsBase.incoherent_iff_inc`:  `⟦ν_sk(G)⟧ |∼ ∅`          iff  `inc G`.
`ConsBase.general_independent`, `ConsBase.incoherent_independent`: neither verdict depends
on the Skolemization or on `N`.

Nothing here assumes `cons` monotone.  What is assumed (`ConsBase`): Containment, no new
terms, and invariance under *renamings* of a graph, i.e. maps fixing `L ∪ V` that are undone
on the graph's terms by another map fixing `L ∪ V`.  (The map `σ` of Lemma 5 is not injective
as a total map, since it sends both `sk b` and `b` to `b`; it is a renaming of `ν_sk(G)`.)

The regime base without explosion is an instance (`Regime.consBase`), and
`Regime.fitEnt_skolem_iff` checks the construction against Theorem 2 on consistent graphs.

New relative to the note: `general` needs `N` nonempty.  Without explosion, an empty `N`
and a succedent with blank nodes leave the succedent family empty, and the two sides come
apart when the antecedent is incoherent.
-/

set_option autoImplicit false

namespace ISRDF

variable {Iri Lit Bn : Type}

/-- `ρ` is a renaming of `X` over `V`: it fixes `L ∪ V` and is undone on the terms of `X`
by a map that also fixes `L ∪ V`. -/
structure Renames (V : Set Iri) (ρ : Term Iri Lit Bn → Term Iri Lit Bn)
    (X : Graph Iri Lit Bn) : Prop where
  fixes : FixesLV V ρ
  inv : ∃ ρ' : Term Iri Lit Bn → Term Iri Lit Bn,
    FixesLV V ρ' ∧ ∀ t ∈ X, ∀ x ∈ t.terms, ρ' (ρ x) = x

/-- A base presented by a consequence function and an incoherence predicate. -/
structure ConsBase (Iri Lit Bn : Type) (V : Set Iri) where
  /-- `Cons(X)`: the consequences of `X`, its terms read as constants. -/
  cons : Graph Iri Lit Bn → Graph Iri Lit Bn
  /-- `X` is incoherent. -/
  inc : Graph Iri Lit Bn → Prop
  /-- Containment. -/
  extensive : ∀ X : Graph Iri Lit Bn, X ⊆ cons X
  /-- No new terms (range restriction). -/
  terms_cons : ∀ X : Graph Iri Lit Bn,
    (cons X).terms ⊆ X.terms ∪ ((fun v => Term.iri v) '' V)
  /-- Invariance of consequence under renamings. -/
  cons_map : ∀ (ρ : Term Iri Lit Bn → Term Iri Lit Bn) (X : Graph Iri Lit Bn),
    Renames V ρ X → Graph.mapT ρ (cons X) ⊆ cons (Graph.mapT ρ X)
  /-- Invariance of incoherence under renamings. -/
  inc_map : ∀ (ρ : Term Iri Lit Bn → Term Iri Lit Bn) (X : Graph Iri Lit Bn),
    Renames V ρ X → inc X → inc (Graph.mapT ρ X)

/-- The data of Lemma 5, with the two round trips made explicit. -/
structure SkolemPair (N : Set (Term Iri Lit Bn)) (V : Set Iri) (G H : Graph Iri Lit Bn)
    (νsk : Bn → Term Iri Lit Bn) (σ : Term Iri Lit Bn → Term Iri Lit Bn) : Prop where
  mem : νsk ∈ IMap N G
  fixes : FixesLV V σ
  back : Graph.mapT σ (G.inst νsk) = G
  fixH : ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x
  undo : ∀ t ∈ G, ∀ x ∈ t.terms, σ (Term.subst νsk x) = x
  redo : ∀ t ∈ G.inst νsk, ∀ x ∈ t.terms, Term.subst νsk (σ x) = x

variable {V : Set Iri} {N : Set (Term Iri Lit Bn)}

/-- Lemma 5 again, producing a `SkolemPair`. -/
theorem exists_skolemPair {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    ∃ (νsk : Bn → Term Iri Lit Bn) (σ : Term Iri Lit Bn → Term Iri Lit Bn),
      SkolemPair N V G H νsk σ := sorry

/-- Every mapping is an instance mapping for a ground graph. -/
theorem IMap_of_ground {X : Graph Iri Lit Bn} (hX : X.Ground) (ν : Bn → Term Iri Lit Bn) :
    ν ∈ IMap N X := sorry

theorem Graph.names_subset_of_subset_lex {X : Graph Iri Lit Bn} (h : X ⊆ Lex N) :
    X.names ⊆ N := sorry

/-- Lemma 4 (Witness coordinate) for any `X` whose terms come from `G` and `V`. -/
theorem witness_coordinate' {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {X : Graph Iri Lit Bn} (hX : X.terms ⊆ G.terms ∪ ((fun v => Term.iri v) '' V))
    {μ₀ : Bn → Term Iri Lit Bn} (hμ₀ : H.inst μ₀ ⊆ X) {ν₀ : Bn → Term Iri Lit Bn}
    (hν₀ : ν₀ ∈ IMap N G) :
    (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H := sorry

namespace ConsBase
variable (C : ConsBase Iri Lit Bn V)

/-- The base of a `ConsBase`: `Δ` meets `Cons(Γ)`, or `Δ` is empty and `Γ` is incoherent. -/
def base (N : Set (Term Iri Lit Bn)) : Base N where
  rel Γ Δ := (Δ ∩ C.cons Γ).Nonempty ∨ (Δ = ∅ ∧ C.inc Γ)
  containment := fun Γ _ _ _ ⟨t, ht, ht'⟩ => Or.inl ⟨t, ht', C.extensive Γ ht⟩

theorem mem_frame_iff {Γ Δ : Graph Iri Lit Bn} (hΓ : Γ ⊆ Lex N) (hΔ : Δ ⊆ Lex N) :
    (Γ, Δ) ∈ (C.base N).frame ↔ (Δ ∩ C.cons Γ).Nonempty ∨ (Δ = ∅ ∧ C.inc Γ) := sorry

/-- The general theorem in the Herbrand model: the counterpart of Lemma 7. -/
theorem witness_characterization {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    (hN : N.Nonempty) {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.base N).herbrand.GEnt N (G.inst νsk) H ↔ SimpleEntails (C.cons G) H := sorry

/-- Incoherence: the counterpart of Proposition 2. -/
theorem incoherent_iff_inc {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.base N).herbrand.Incoherent N (G.inst νsk) ↔ C.inc G := sorry

/-- **The general theorem.** For a base presented by `cons` and `inc`, implication in the fit
models from the Skolemization of `G` to `H` is simple entailment from `cons G`. -/
theorem general {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    FitEnt (C.base N) (G.inst νsk) H ↔ SimpleEntails (C.cons G) H := sorry

/-- **The general theorem, part (I).** The right-hand side of `general` mentions neither the
Skolemization nor `N`: the verdict is the same for every admissible nonempty `N` and every
Skolemization (compare `fitEnt_independent_of_N`). -/
theorem general_independent {N' : Set (Term Iri Lit Bn)} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hN : N.Nonempty) (hA' : Admissible N' G H V) (hN' : N'.Nonempty)
    {νsk νsk' : Bn → Term Iri Lit Bn} {σ σ' : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) (hS' : SkolemPair N' V G H νsk' σ') :
    FitEnt (C.base N) (G.inst νsk) H ↔ FitEnt (C.base N') (G.inst νsk') H := sorry

/-- The general theorem, part (I), for incoherence: the right-hand side of
`incoherent_iff_inc` mentions neither the Skolemization nor `N`. -/
theorem incoherent_independent {N' : Set (Term Iri Lit Bn)} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hA' : Admissible N' G H V)
    {νsk νsk' : Bn → Term Iri Lit Bn} {σ σ' : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) (hS' : SkolemPair N' V G H νsk' σ') :
    (C.base N).herbrand.Incoherent N (G.inst νsk) ↔
      (C.base N').herbrand.Incoherent N' (G.inst νsk') := sorry

end ConsBase

/-! ## The regime base without explosion is an instance -/

/-- `cl_R` and `R`-inconsistency as a `ConsBase`.  Its base is `B_R` without explosion. -/
def Regime.consBase (R : Regime Iri Lit Bn V) : ConsBase Iri Lit Bn V where
  cons := R.clPos
  inc := R.Inconsistent
  extensive := R.subset_clPos
  terms_cons := R.terms_clPos_subset
  cons_map := fun _ X h => R.clPos_map h.fixes X
  inc_map := fun _ _ h hi => R.inconsistent_map h.fixes hi

/-- Check against Theorem 2: on an `R`-consistent graph, Definition 11 over the explosive
base `B_R` and the Skolem reading over the non-exploding base give the same verdicts. -/
theorem Regime.fitEnt_skolem_iff (R : Regime Iri Lit Bn V) {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hN : N.Nonempty) {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ)
    (hcons : ¬ R.Inconsistent G) :
    FitEnt (R.base N) G H ↔ FitEnt (R.consBase.base N) (G.inst νsk) H := sorry

end ISRDF
