import ISRDF.General

/-!
# Implication-Space Semantics for RDF — one spine for the monotone and the general case

`Semantics.lean` proves Theorem 2 for the base `B_R` of a regime (Definition 11 on both
sides, explosion).  `General.lean` proves the general theorem for a base given by `cons` and
`inc` (Skolem reading of the antecedent, no explosion).  The two proofs share their middle
and are linked only by `Regime.fitEnt_skolem_iff`, on `R`-consistent graphs.

This file makes one chain of them.  It adds declarations only.

* **A ground antecedent is one pair** (`Model.gEnt_ground_iff`,
  `Model.incoherent_ground_iff`): for ground `Γ`, Definition 11 reduces to Definition 10.
* **Definition 11 gives the Skolem reading, in every model**
  (`Model.gEnt_inst_of_gEnt`, `fitEnt_inst_of_fitEnt`): nothing is assumed about the base.
* **The base with or without explosion** (`ConsBase.baseWith e`): `Γ |~ Δ` iff `Δ` meets
  `cons Γ`, or `inc Γ` and (`e` or `Δ = ∅`).  `e := False` is `ConsBase.base`
  (`ConsBase.baseWith_false`); `e := True` at a regime is `B_R` (`Regime.base_eq_baseWith`).
* **The general theorem for both** (`ConsBase.witness_characterization_with`,
  `ConsBase.incoherent_iff_inc_with`, `ConsBase.general_with`).  The hypothesis on `N` is
  `e ∨ N.Nonempty`: with explosion `N` may be empty.
* **The bridge** (`ConsBase.InstMonotone.gEnt_iff_skolem`,
  `ConsBase.InstMonotone.incoherent_iff_skolem`, `ConsBase.InstMonotone.fitEnt_iff_skolem`):
  on a base that is monotone and invariant under instance mappings
  (`ConsBase.InstMonotone`), Definition 11 and the Skolem reading of the antecedent agree.
* **Theorem 2 and Proposition 2 as corollaries** (`closure_regimes_of_general`,
  `incoherence_recovery_of_general`), with the statements of `closure_regimes` and
  `incoherence_recovery`, and proofs that do not use Lemma 7, Proposition 2, Lemma 4 or
  Lemma 5 of `Semantics.lean`.
-/

set_option autoImplicit false

namespace ISRDF

variable {Iri Lit Bn : Type} {V : Set Iri} {N : Set (Term Iri Lit Bn)}

/-! ## A ground antecedent is one pair -/

/-- An instance of `G` over an admissible `N` is ground. -/
theorem Admissible.inst_ground {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {ν : Bn → Term Iri Lit Bn} (hν : ν ∈ IMap N G) : (G.inst ν).Ground := sorry

namespace Model
variable (M : Model Iri Lit Bn)

/-- Every instance of a ground graph is the graph, so the bearers of a nonempty family of
instances are the bearers of the graph. -/
theorem biUnion_inst_of_ground {Γ : Graph Iri Lit Bn} (hΓ : Γ.Ground)
    {x : Set (Bn → Term Iri Lit Bn)} (hne : x.Nonempty) :
    (⋃ ν ∈ x, M.brG (Γ.inst ν)) = M.brG Γ := sorry

/-- **A ground antecedent is one pair.**  For ground `Γ`, `⟦Γ⟧ |∼ ⟦H⟧` iff every selection
from the instances of `H` gives a good implication with antecedent `B(Γ)`.  (`ν₀` is any
map; it only witnesses that the family of instance mappings is not empty.) -/
theorem gEnt_ground_iff {Γ H : Graph Iri Lit Bn} (hΓ : Γ.Ground)
    (ν₀ : Bn → Term Iri Lit Bn) :
    M.GEnt N Γ H ↔
      ∀ S : (Bn → Term Iri Lit Bn) → Set (Triple M.Obj),
        (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (H.inst μ)) →
        (M.brG Γ, ⋃ μ ∈ IMap N H, S μ) ∈ M.I := sorry

/-- A ground antecedent is one pair, for incoherence. -/
theorem incoherent_ground_iff {Γ : Graph Iri Lit Bn} (hΓ : Γ.Ground)
    (ν₀ : Bn → Term Iri Lit Bn) :
    M.Incoherent N Γ ↔ (M.brG Γ, (∅ : Set (Triple M.Obj))) ∈ M.I := sorry

/-! ## Definition 11 gives the Skolem reading, in every model -/

/-- If `⟦G⟧ |∼ ⟦H⟧` with `G` read by Definition 11, then `⟦ν(G)⟧ |∼ ⟦H⟧` for every ground
instance `ν(G)` over `N`: the family of Definition 11 contains the singleton `{ν}`.  Nothing
is assumed about the model. -/
theorem gEnt_inst_of_gEnt {G H : Graph Iri Lit Bn} {ν : Bn → Term Iri Lit Bn}
    (hν : ν ∈ IMap N G) (hΓ : (G.inst ν).Ground) (h : M.GEnt N G H) :
    M.GEnt N (G.inst ν) H := sorry

/-- The same for incoherence. -/
theorem incoherent_inst_of_incoherent {G : Graph Iri Lit Bn} {ν : Bn → Term Iri Lit Bn}
    (hν : ν ∈ IMap N G) (hΓ : (G.inst ν).Ground) (h : M.Incoherent N G) :
    M.Incoherent N (G.inst ν) := sorry

end Model

/-- Definition 11 never grants what the Skolem reading denies: for every base, implication
in the fit models from `G` gives implication from each ground instance of `G`. -/
theorem fitEnt_inst_of_fitEnt (B : Base N) {G H : Graph Iri Lit Bn}
    {ν : Bn → Term Iri Lit Bn} (hν : ν ∈ IMap N G) (hΓ : (G.inst ν).Ground)
    (h : FitEnt B G H) : FitEnt B (G.inst ν) H := sorry

/-! ## The base with or without explosion -/

/-- Two bases with the same relation are the same base. -/
theorem Base.ext_rel {B B' : Base N} (h : ∀ Γ Δ, B.rel Γ Δ ↔ B'.rel Γ Δ) : B = B' := sorry

namespace ConsBase
variable (C : ConsBase Iri Lit Bn V)

/-- The base of a `ConsBase`, exploding when `e` holds: `Δ` meets `Cons(Γ)`, or `Γ` is
incoherent and either `e` or `Δ = ∅`. -/
def baseWith (e : Prop) (N : Set (Term Iri Lit Bn)) : Base N where
  rel Γ Δ := (Δ ∩ C.cons Γ).Nonempty ∨ (C.inc Γ ∧ (e ∨ Δ = ∅))
  containment := fun Γ _ _ _ ⟨t, ht, ht'⟩ => Or.inl ⟨t, ht', C.extensive Γ ht⟩

/-- Without explosion it is `ConsBase.base`. -/
theorem baseWith_false : C.baseWith False N = C.base N := sorry

theorem mem_frame_with_iff {e : Prop} {Γ Δ : Graph Iri Lit Bn} (hΓ : Γ ⊆ Lex N)
    (hΔ : Δ ⊆ Lex N) :
    (Γ, Δ) ∈ (C.baseWith e N).frame ↔
      (Δ ∩ C.cons Γ).Nonempty ∨ (C.inc Γ ∧ (e ∨ Δ = ∅)) := sorry

/-! ## The general theorem, with or without explosion -/

/-- **The general theorem in the Herbrand model, with or without explosion.**  The
counterpart of Lemma 7 for the Skolem reading of the antecedent.  With explosion (`e`) the
right-hand side gains the disjunct `inc G` and `N` may be empty; without it `N` must be
nonempty. -/
theorem witness_characterization_with {e : Prop} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hN : e ∨ N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.GEnt N (G.inst νsk) H ↔
      (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H := sorry

/-- **Incoherence, with or without explosion.**  The counterpart of Proposition 2.  The flag
makes no difference: the succedent is empty. -/
theorem incoherent_iff_inc_with {e : Prop} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.Incoherent N (G.inst νsk) ↔ C.inc G := sorry

/-- **The general theorem, with or without explosion.** -/
theorem general_with {e : Prop} {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    (hN : e ∨ N.Nonempty) {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ) :
    FitEnt (C.baseWith e N) (G.inst νsk) H ↔ (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H := sorry

/-! The three results of `General.lean` are the case without explosion. -/

/-- `ConsBase.witness_characterization` from the flagged form. -/
theorem witness_characterization_of_with {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    (hN : N.Nonempty) {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.base N).herbrand.GEnt N (G.inst νsk) H ↔ SimpleEntails (C.cons G) H := sorry

/-- `ConsBase.incoherent_iff_inc` from the flagged form. -/
theorem incoherent_iff_inc_of_with {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.base N).herbrand.Incoherent N (G.inst νsk) ↔ C.inc G := sorry

/-- `ConsBase.general` from the flagged form. -/
theorem general_of_with {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    FitEnt (C.base N) (G.inst νsk) H ↔ SimpleEntails (C.cons G) H := sorry

/-! ## The bridge: Definition 11 and the Skolem reading on monotone bases -/

/-- A base is monotone and invariant under instance mappings: `cons` and `inc` are monotone,
and both are preserved by every substitution of terms for blank nodes (which may merge
terms).  Regimes have these properties; a base with defeaters in general has neither. -/
structure InstMonotone : Prop where
  cons_mono : ∀ {X Y : Graph Iri Lit Bn}, X ⊆ Y → C.cons X ⊆ C.cons Y
  inc_mono : ∀ {X Y : Graph Iri Lit Bn}, X ⊆ Y → C.inc X → C.inc Y
  cons_inst : ∀ (ν : Bn → Term Iri Lit Bn) (X : Graph Iri Lit Bn),
    (C.cons X).inst ν ⊆ C.cons (X.inst ν)
  inc_inst : ∀ (ν : Bn → Term Iri Lit Bn) (X : Graph Iri Lit Bn), C.inc X → C.inc (X.inst ν)

variable {C}

/-- On a monotone base the right-hand side of the general theorem gives `⟦G⟧ |∼ ⟦H⟧` with
`G` read by Definition 11.  This is the "if" half of Lemma 7.  It needs no Skolemization and
no assumption on `N` beyond admissibility. -/
theorem InstMonotone.gEnt_of_cons {e : Prop} (hM : C.InstMonotone) {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (h : (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H) :
    (C.baseWith e N).herbrand.GEnt N G H := sorry

/-- On a monotone base an incoherent `G` has an incoherent content under Definition 11.
The "if" half of Proposition 2. -/
theorem InstMonotone.incoherent_of_inc {e : Prop} (hM : C.InstMonotone)
    {G : Graph Iri Lit Bn} (hG : G.names ⊆ N) (hi : C.inc G) :
    (C.baseWith e N).herbrand.Incoherent N G := sorry

/-- **The bridge, in the Herbrand model.**  On a monotone base, reading the antecedent by
Definition 11 and reading it through its Skolemization give the same verdict.  From left to
right nothing about the base is used (`Model.gEnt_inst_of_gEnt`). -/
theorem InstMonotone.gEnt_iff_skolem {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : e ∨ N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.GEnt N G H ↔
      (C.baseWith e N).herbrand.GEnt N (G.inst νsk) H := sorry

/-- The bridge for incoherence. -/
theorem InstMonotone.incoherent_iff_skolem {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.Incoherent N G ↔
      (C.baseWith e N).herbrand.Incoherent N (G.inst νsk) := sorry

/-- **The bridge, in the fit models.** -/
theorem InstMonotone.fitEnt_iff_skolem {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : e ∨ N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    FitEnt (C.baseWith e N) G H ↔ FitEnt (C.baseWith e N) (G.inst νsk) H := sorry

/-- **The general theorem with Definition 11 in antecedent position**, for a monotone base:
`G ⊨ H` in the fit models iff (`e` and `G` is incoherent) or `Cons(G)` simply entails `H`.
Theorem 2 is the case of a regime with `e := True`. -/
theorem InstMonotone.general_def11 {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : e ∨ N.Nonempty) :
    FitEnt (C.baseWith e N) G H ↔ (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H := sorry

/-- Proposition 2 with Definition 11, for a monotone base. -/
theorem InstMonotone.incoherent_def11 {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    (C.baseWith e N).herbrand.Incoherent N G ↔ C.inc G := sorry

end ConsBase

/-! ## Theorem 2 and Proposition 2 as corollaries -/

namespace Regime
variable (R : Regime Iri Lit Bn V)

/-- The base of a regime is monotone and invariant under instance mappings. -/
theorem consBase_instMonotone : R.consBase.InstMonotone := sorry

/-- `B_R` is the exploding base of `cl_R` and `R`-inconsistency. -/
theorem base_eq_baseWith : R.base N = R.consBase.baseWith True N := sorry

/-- `Regime.fitEnt_skolem_iff` without its consistency hypothesis: over `B_R` itself,
Definition 11 and the Skolem reading of the antecedent agree on every graph. -/
theorem fitEnt_iff_skolem {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    FitEnt (R.base N) G H ↔ FitEnt (R.base N) (G.inst νsk) H := sorry

end Regime

/-- **Theorem 2 (Closure regimes), from the general theorem.**  The statement of
`closure_regimes`; the proof is Theorem 1, the bridge and the general theorem with
explosion.  It does not use Lemma 7 (`witness_characterization`), Lemma 4
(`witness_coordinate`) or Lemma 5 (`skolemization`) of `Semantics.lean`. -/
theorem closure_regimes_of_general (R : Regime Iri Lit Bn V) {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) : FitEnt (R.base N) G H ↔ R.Entails G H := sorry

/-- **Proposition 2 (Incoherence recovery), from the general theorem.**  The statement of
`incoherence_recovery`. -/
theorem incoherence_recovery_of_general (R : Regime Iri Lit Bn V) {G : Graph Iri Lit Bn}
    (hA : Admissible N G ∅ V) : (R.base N).herbrand.Incoherent N G ↔ R.Inconsistent G := sorry

/-! ## The older lemmas as special cases -/

/-- Lemma 4 (`witness_coordinate`) is `witness_coordinate'` at `X = cl_R(G) \ {⊥}`. -/
theorem witness_coordinate_of_general (R : Regime Iri Lit Bn V) {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) {μ₀ : Bn → Term Iri Lit Bn} (hμ₀ : H.inst μ₀ ⊆ R.clPos G)
    {ν₀ : Bn → Term Iri Lit Bn} (hν₀ : ν₀ ∈ IMap N G) :
    (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H := sorry

/-- Lemma 5 (`skolemization`) is `exists_skolemPair` without the two round trips. -/
theorem skolemization_of_skolemPair {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    ∃ (νsk : Bn → Term Iri Lit Bn) (σ : Term Iri Lit Bn → Term Iri Lit Bn),
      νsk ∈ IMap N G ∧ FixesLV V σ ∧ Graph.mapT σ (G.inst νsk) = G ∧
      (∀ t ∈ H, ∀ x ∈ t.terms, σ x = x) := sorry

end ISRDF
