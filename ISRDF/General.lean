import ISRDF.Skolem

/-!
# Implication-Space Semantics for RDF — the general theorem

A base given only by a consequence function `cons` and an incoherence predicate `inc`
(`ConsBase`), with or without explosion (`ConsBase.baseWith e`).  Nothing here assumes
`cons` monotone.  What is assumed: Containment, no new terms, and invariance under
*renamings* of a graph, i.e. maps fixing `L ∪ V` that are undone on the graph's terms by
another map fixing `L ∪ V`.  (The map `σ` of Lemma 5 is not injective as a total map, since
it sends both `sk b` and `b` to `b`; it is a renaming of `ν_sk(G)`.)

A graph in antecedent position is read through its Skolemization `ν_sk(G)`, which is
ground; a graph in succedent position keeps Definition 11.

**The general theorem** (`ConsBase.general_with`):

    ν_sk(G) ⊨ H in the fit models   iff   (e and inc G) or cons G simply entails H.

It is proved once, here, and everything else in the library is a corollary of it: the case
without explosion (`ConsBase.general`), and Theorem 2 for regimes (`Bridge.lean`).

The proof is a chain of five equivalences, each a lemma of its own:

1. Theorem 1 (`recovery`): the fit models may be replaced by the Herbrand model.
2. A ground antecedent is one pair (`Base.herbrand_gEnt_ground_iff`): the Herbrand model
   entails `H` from `ν_sk(G)` iff the base relates `ν_sk(G)` to what every selection from
   the instances of `H` selects.
3. Selections (`ConsBase.rel_selections_iff`): that holds iff (`e` and `inc`) or some
   instance of `H` lies inside `cons (ν_sk(G))`.  This is the one place where the shape of
   the succedent content, a power-symjunction, is used
   (`exists_subset_iff_forall_selection_meets`).
4. Renaming (`ConsBase.cons_skolem`, `ConsBase.inc_skolem_iff`): `cons` and `inc` commute
   with Skolemization.
5. Skolemization and simple entailment (`SkolemPair.simpleEntails_iff`): some instance of
   `H` over `N` lies in the Skolemization of `cons G` iff `cons G` simply entails `H`.

Without explosion the theorem needs `N` nonempty: with an empty `N` and blank nodes in `H`
there is no instance of `H`, every selection is empty, and the two sides come apart when
the antecedent is incoherent.  Hence the hypothesis `e ∨ N.Nonempty`.
-/

set_option autoImplicit false

namespace ISRDF

variable {Iri Lit Bn : Type}

/-! ## Bases given by consequence and incoherence -/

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

variable {V : Set Iri} {N : Set (Term Iri Lit Bn)}

/-! ## Step 3: selections -/

/-- **Selections against a set.**  Some member of a family lies inside `C` iff every
selection from the family, a nonempty part of each member, meets `C`.

If no member lies inside `C`, select from each member the part outside `C`. -/
theorem exists_subset_iff_forall_selection_meets {ι α : Type} (I : Set ι) (A : ι → Set α)
    (C : Set α) :
    (∃ i ∈ I, A i ⊆ C) ↔
      ∀ S : ι → Set α, (∀ i ∈ I, (S i).Nonempty ∧ S i ⊆ A i) →
        ((⋃ i ∈ I, S i) ∩ C).Nonempty := by
  constructor
  · rintro ⟨i, hi, hsub⟩ S hS
    obtain ⟨a, ha⟩ := (hS i hi).1
    exact ⟨a, Set.mem_biUnion hi ha, hsub ((hS i hi).2 ha)⟩
  · intro h
    by_contra hne
    simp only [not_exists, not_and] at hne
    obtain ⟨a, ha, haC⟩ := h (fun i => A i \ C)
      (fun i hi => ⟨Set.sdiff_nonempty.2 (hne i hi), Set.sdiff_subset⟩)
    simp only [Set.mem_iUnion, exists_prop] at ha
    obtain ⟨i, -, -, hnot⟩ := ha
    exact hnot haC

namespace ConsBase
variable (C : ConsBase Iri Lit Bn V)

/-- The base of a `ConsBase`, exploding when `e` holds: `Δ` meets `Cons(Γ)`, or `Γ` is
incoherent and either `e` or `Δ = ∅`. -/
def baseWith (e : Prop) (N : Set (Term Iri Lit Bn)) : Base N where
  rel Γ Δ := (Δ ∩ C.cons Γ).Nonempty ∨ (C.inc Γ ∧ (e ∨ Δ = ∅))
  containment := fun Γ _ _ _ ⟨t, ht, ht'⟩ => Or.inl ⟨t, ht', C.extensive Γ ht⟩

/-- The base of a `ConsBase` without explosion: `Δ` meets `Cons(Γ)`, or `Δ` is empty and `Γ`
is incoherent. -/
def base (N : Set (Term Iri Lit Bn)) : Base N where
  rel Γ Δ := (Δ ∩ C.cons Γ).Nonempty ∨ (Δ = ∅ ∧ C.inc Γ)
  containment := fun Γ _ _ _ ⟨t, ht, ht'⟩ => Or.inl ⟨t, ht', C.extensive Γ ht⟩

/-- Without explosion `baseWith` is `base`. -/
theorem baseWith_false : C.baseWith False N = C.base N :=
  Base.ext_rel fun Γ Δ => by
    show ((Δ ∩ C.cons Γ).Nonempty ∨ (C.inc Γ ∧ (False ∨ Δ = ∅))) ↔
      ((Δ ∩ C.cons Γ).Nonempty ∨ (Δ = ∅ ∧ C.inc Γ))
    rw [false_or, and_comm]

theorem mem_frame_iff {Γ Δ : Graph Iri Lit Bn} (hΓ : Γ ⊆ Lex N) (hΔ : Δ ⊆ Lex N) :
    (Γ, Δ) ∈ (C.base N).frame ↔ (Δ ∩ C.cons Γ).Nonempty ∨ (Δ = ∅ ∧ C.inc Γ) :=
  (C.base N).mem_frame_iff hΓ hΔ

/-- Either base relates `Γ` to the empty succedent iff `Γ` is incoherent. -/
theorem baseWith_rel_empty (e : Prop) (Γ : Graph Iri Lit Bn) :
    (C.baseWith e N).rel Γ ∅ ↔ C.inc Γ := by
  show ((∅ ∩ C.cons Γ).Nonempty ∨ (C.inc Γ ∧ (e ∨ (∅ : Graph Iri Lit Bn) = ∅))) ↔ C.inc Γ
  rw [Set.empty_inter]
  exact ⟨fun h => h.elim (fun h => (Set.not_nonempty_empty h).elim) (fun h => h.1),
    fun h => Or.inr ⟨h, Or.inr rfl⟩⟩

/-- **The base on selections.**  The base relates `Γ` to what every selection from the
instances of `H` selects iff (`e` and `Γ` is incoherent) or some instance of `H` over `N`
lies inside `Cons(Γ)`.

A selection that misses `Cons(Γ)` can only be related to `Γ` by incoherence, and then
either by explosion or because it is empty; it is not empty when `N` has a name. -/
theorem rel_selections_iff {e : Prop} (hN : e ∨ N.Nonempty) (Γ H : Graph Iri Lit Bn) :
    (∀ S, Selection N H S → (C.baseWith e N).rel Γ (⋃ μ ∈ IMap N H, S μ)) ↔
      (e ∧ C.inc Γ) ∨ ∃ μ ∈ IMap N H, H.inst μ ⊆ C.cons Γ := by
  have hsel := exists_subset_iff_forall_selection_meets (IMap N H) (fun μ => H.inst μ)
    (C.cons Γ)
  constructor
  · intro h
    by_cases hw : ∃ μ ∈ IMap N H, H.inst μ ⊆ C.cons Γ
    · exact Or.inr hw
    · -- some selection misses the consequences
      obtain ⟨S, hSn⟩ := not_forall.1 (mt hsel.2 hw)
      obtain ⟨hS, hmiss⟩ := Classical.not_imp.1 hSn
      rcases h S hS with hmeet | ⟨hi, he | hempty⟩
      · exact (hmiss hmeet).elim
      · exact Or.inl ⟨he, hi⟩
      · rcases hN with he | ⟨n, hn⟩
        · exact Or.inl ⟨he, hi⟩
        · -- `N` has a name, so `H` has an instance over `N` and the selection is not empty
          have hμ : (fun _ : Bn => n) ∈ IMap N H := fun _ _ => hn
          obtain ⟨t, ht⟩ := (hS _ hμ).1
          have hmem : t ∈ ⋃ μ ∈ IMap N H, S μ := Set.mem_biUnion hμ ht
          rw [hempty] at hmem
          exact (Set.notMem_empty _ hmem).elim
  · rintro (⟨he, hi⟩ | hw) S hS
    · exact Or.inr ⟨hi, Or.inl he⟩
    · exact Or.inl (hsel.1 hw S hS)

/-! ## Step 4: consequence and incoherence commute with Skolemization -/

section Skolem
variable {G H : Graph Iri Lit Bn} {νsk : Bn → Term Iri Lit Bn}
  {σ : Term Iri Lit Bn → Term Iri Lit Bn}

/-- The Skolemization is a renaming of `G`. -/
theorem _root_.ISRDF.SkolemPair.renames_skolem (hS : SkolemPair N V G H νsk σ) :
    Renames V (Term.subst νsk) G :=
  ⟨fixesLV_subst V νsk, σ, hS.fixes, hS.undo⟩

/-- Its inverse `σ` is a renaming of `ν_sk(G)`. -/
theorem _root_.ISRDF.SkolemPair.renames_unskolem (hS : SkolemPair N V G H νsk σ) :
    Renames V σ (G.inst νsk) :=
  ⟨hS.fixes, Term.subst νsk, fixesLV_subst V νsk, hS.redo⟩

/-- **Consequence commutes with Skolemization**: `Cons(ν_sk(G)) = ν_sk(Cons(G))`.

Invariance under the renaming `ν_sk` gives one inclusion.  For the other, a consequence `t`
of `ν_sk(G)` goes to a consequence `σ(t)` of `G` by invariance under the renaming `σ`, and
`ν_sk(σ(t)) = t` because `Cons` introduces no new terms. -/
theorem cons_skolem (hS : SkolemPair N V G H νsk σ) :
    C.cons (G.inst νsk) = (C.cons G).inst νsk := by
  apply Set.Subset.antisymm
  · intro t ht
    have hσt : t.map σ ∈ C.cons (Graph.mapT σ (G.inst νsk)) :=
      C.cons_map σ _ hS.renames_unskolem ⟨t, ht, rfl⟩
    rw [hS.back] at hσt
    refine ⟨t.map σ, hσt, hS.subst_unskolem fun x hx => ?_⟩
    rcases C.terms_cons _ ⟨t, ht, hx⟩ with h | ⟨v, hv, hveq⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, hveq.symm⟩
  · exact C.cons_map (Term.subst νsk) G hS.renames_skolem

/-- **Incoherence commutes with Skolemization.** -/
theorem inc_skolem_iff (hS : SkolemPair N V G H νsk σ) : C.inc (G.inst νsk) ↔ C.inc G := by
  constructor
  · intro h
    have h' := C.inc_map σ _ hS.renames_unskolem h
    rwa [hS.back] at h'
  · exact C.inc_map (Term.subst νsk) G hS.renames_skolem

end Skolem

/-! ## The general theorem -/

/-- **The general theorem in the Herbrand model** (the counterpart of Lemma 7): steps 2 to 5
of the chain in the header of this file. -/
theorem witness_characterization_with {e : Prop} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hN : e ∨ N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.GEnt N (G.inst νsk) H ↔
      (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H := by
  rw [Base.herbrand_gEnt_ground_iff _ (hA.inst_ground hS.mem)
      (Graph.inst_subset_lex hA.hG hS.mem) hA.hH,          -- 2. one pair
    C.rel_selections_iff hN,                                -- 3. selections
    C.inc_skolem_iff hS, C.cons_skolem hS,                  -- 4. renaming
    hS.simpleEntails_iff hA (C.terms_cons G)]               -- 5. Skolem and simple entailment

/-- **Incoherence** (the counterpart of Proposition 2).  The explosion flag makes no
difference: the succedent is empty. -/
theorem incoherent_iff_inc_with {e : Prop} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.Incoherent N (G.inst νsk) ↔ C.inc G := by
  rw [Base.herbrand_incoherent_ground_iff _ (hA.inst_ground hS.mem)
      (Graph.inst_subset_lex hA.hG hS.mem),
    C.baseWith_rel_empty, C.inc_skolem_iff hS]

/-- **The general theorem.**  For a base presented by `cons` and `inc`, with or without
explosion, implication in the fit models from the Skolemization of `G` to `H` holds iff
(`e` and `G` is incoherent) or `Cons(G)` simply entails `H`. -/
theorem general_with {e : Prop} {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    (hN : e ∨ N.Nonempty) {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ) :
    FitEnt (C.baseWith e N) (G.inst νsk) H ↔ (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H :=
  (recovery (C.baseWith e N)
      (Graph.names_subset_of_subset_lex (Graph.inst_subset_lex hA.hG hS.mem)) hA.hH).trans
    (C.witness_characterization_with hA hN hS)

/-! ### Without explosion -/

/-- The general theorem in the Herbrand model, without explosion. -/
theorem witness_characterization {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    (hN : N.Nonempty) {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.base N).herbrand.GEnt N (G.inst νsk) H ↔ SimpleEntails (C.cons G) H := by
  rw [← C.baseWith_false]
  exact (C.witness_characterization_with hA (Or.inr hN) hS).trans
    ⟨fun h => h.resolve_left fun h' => h'.1, Or.inr⟩

/-- Incoherence, without explosion. -/
theorem incoherent_iff_inc {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.base N).herbrand.Incoherent N (G.inst νsk) ↔ C.inc G := by
  rw [← C.baseWith_false]
  exact C.incoherent_iff_inc_with hA hS

/-- **The general theorem, without explosion.**  Implication in the fit models from the
Skolemization of `G` to `H` is simple entailment from `cons G`. -/
theorem general {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    FitEnt (C.base N) (G.inst νsk) H ↔ SimpleEntails (C.cons G) H := by
  rw [← C.baseWith_false]
  exact (C.general_with hA (Or.inr hN) hS).trans
    ⟨fun h => h.resolve_left fun h' => h'.1, Or.inr⟩

/-- **The general theorem, part (I).** The right-hand side of `general` mentions neither the
Skolemization nor `N`: the verdict is the same for every admissible nonempty `N` and every
Skolemization (compare `fitEnt_independent_of_N`). -/
theorem general_independent {N' : Set (Term Iri Lit Bn)} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hN : N.Nonempty) (hA' : Admissible N' G H V) (hN' : N'.Nonempty)
    {νsk νsk' : Bn → Term Iri Lit Bn} {σ σ' : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) (hS' : SkolemPair N' V G H νsk' σ') :
    FitEnt (C.base N) (G.inst νsk) H ↔ FitEnt (C.base N') (G.inst νsk') H :=
  (C.general hA hN hS).trans (C.general hA' hN' hS').symm

/-- The general theorem, part (I), for incoherence: the right-hand side of
`incoherent_iff_inc` mentions neither the Skolemization nor `N`. -/
theorem incoherent_independent {N' : Set (Term Iri Lit Bn)} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hA' : Admissible N' G H V)
    {νsk νsk' : Bn → Term Iri Lit Bn} {σ σ' : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) (hS' : SkolemPair N' V G H νsk' σ') :
    (C.base N).herbrand.Incoherent N (G.inst νsk) ↔
      (C.base N').herbrand.Incoherent N' (G.inst νsk') :=
  (C.incoherent_iff_inc hA hS).trans (C.incoherent_iff_inc hA' hS').symm

end ConsBase

/-! ## A regime is an instance -/

/-- `cl_R` and `R`-inconsistency as a `ConsBase`. -/
def Regime.consBase (R : Regime Iri Lit Bn V) : ConsBase Iri Lit Bn V where
  cons := R.clPos
  inc := R.Inconsistent
  extensive := R.subset_clPos
  terms_cons := R.terms_clPos_subset
  cons_map := fun _ X h => R.clPos_map h.fixes X
  inc_map := fun _ _ h hi => R.inconsistent_map h.fixes hi

end ISRDF
