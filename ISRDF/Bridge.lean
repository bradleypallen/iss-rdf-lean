import ISRDF.General

/-!
# Implication-Space Semantics for RDF — monotone bases, and Theorem 2

The general theorem (`General.lean`) reads the antecedent through its Skolemization.  The
note's Theorem 2 reads it by Definition 11.  This file shows when the two readings agree,
and derives Theorem 2 and its corollaries from the general theorem.

* **Definition 11 gives the Skolem reading, for every base**
  (`Model.gEnt_inst_of_gEnt`, in `Semantics.lean`): the family of Definition 11 contains the
  one Skolem instance.
* **On a monotone base the converse holds** (`ConsBase.InstMonotone.gEnt_of_cons`): if
  `cons` and `inc` are monotone and preserved by every instance mapping
  (`ConsBase.InstMonotone`), a simple-entailment witness for `cons G` serves every family
  of instances of `G`.
* **So on a monotone base the two readings agree** (`InstMonotone.gEnt_iff_skolem`,
  `fitEnt_iff_skolem`), and the general theorem holds with Definition 11 in antecedent
  position (`InstMonotone.gEnt_def11`, `general_def11`, `incoherent_def11`).
* **A regime is a monotone base with explosion** (`Regime.consBase_instMonotone`,
  `Regime.base_eq_baseWith`), which gives Lemma 7 (`witness_characterization`),
  Proposition 2 (`incoherence_recovery`), Theorem 2 (`closure_regimes`) and Corollary 1
  (`simple_entailment_recovery`).

Without monotonicity the bridge holds in one direction only; `Examples.E0_def11_vs_skolem`
shows the other direction failing.
-/

set_option autoImplicit false

namespace ISRDF

variable {Iri Lit Bn : Type} {V : Set Iri} {N : Set (Term Iri Lit Bn)}

namespace ConsBase
variable (C : ConsBase Iri Lit Bn V)

/-! ## Monotone bases -/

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

/-- **On a monotone base, a witness serves every family of instances.**  If (`e` and `G` is
incoherent) or `Cons(G)` simply entails `H`, then `⟦G⟧ |∼ ⟦H⟧` with `G` read by
Definition 11.  This is the "if" half of Lemma 7.

Take any instance `ν₀(G)` in the family.  The witness `μ₀` composed with `ν₀` is an instance
mapping of `H` over `N` (Lemma 4), its instance of `H` lies in `Cons(ν₀(G))`, and so in the
consequences of the whole family; and every selection has a triple in that instance. -/
theorem InstMonotone.gEnt_of_cons {e : Prop} (hM : C.InstMonotone) {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (h : (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H) :
    (C.baseWith e N).herbrand.GEnt N G H := by
  rw [Base.herbrand_gEnt_iff _ hA.hG hA.hH]
  rintro x hx ⟨ν₀, hν₀⟩ S hS
  have hsub : G.inst ν₀ ⊆ ⋃ ν ∈ x, G.inst ν :=
    Set.subset_biUnion_of_mem (u := fun ν => G.inst ν) hν₀
  rcases h with ⟨he, hi⟩ | ⟨μ₀, hμ₀⟩
  · exact Or.inr ⟨hM.inc_mono hsub (hM.inc_inst ν₀ G hi), Or.inl he⟩
  · have hμ' := witness_coordinate' hA (C.terms_cons G) hμ₀ (hx hν₀)
    obtain ⟨b, hb⟩ := (hS _ hμ').1
    refine Or.inl ⟨b, Set.mem_biUnion hμ' hb, ?_⟩
    have hb' := (hS _ hμ').2 hb
    rw [← Graph.inst_inst] at hb'
    have hchain : Graph.inst ν₀ (H.inst μ₀) ⊆ C.cons (⋃ ν ∈ x, G.inst ν) :=
      calc Graph.inst ν₀ (H.inst μ₀) ⊆ Graph.inst ν₀ (C.cons G) := Graph.inst_mono _ hμ₀
        _ ⊆ C.cons (G.inst ν₀) := hM.cons_inst ν₀ G
        _ ⊆ C.cons (⋃ ν ∈ x, G.inst ν) := hM.cons_mono hsub
    exact hchain hb'

/-- On a monotone base an incoherent `G` has an incoherent content under Definition 11.
The "if" half of Proposition 2. -/
theorem InstMonotone.incoherent_of_inc {e : Prop} (hM : C.InstMonotone)
    {G : Graph Iri Lit Bn} (hG : G.names ⊆ N) (hi : C.inc G) :
    (C.baseWith e N).herbrand.Incoherent N G := by
  rw [Base.herbrand_incoherent_iff _ hG]
  rintro x - ⟨ν₀, hν₀⟩
  exact Or.inr ⟨hM.inc_mono (Set.subset_biUnion_of_mem (u := fun ν => G.inst ν) hν₀)
    (hM.inc_inst ν₀ G hi), Or.inr rfl⟩

/-! ## The general theorem with Definition 11 in antecedent position -/

/-- **The general theorem in the Herbrand model, with Definition 11 in antecedent
position**, for a monotone base.  From left to right: Definition 11 gives the Skolem
instance, and the general theorem applies to it.  From right to left: a witness serves
every family. -/
theorem InstMonotone.gEnt_def11 {e : Prop} (hM : C.InstMonotone) {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hN : e ∨ N.Nonempty) :
    (C.baseWith e N).herbrand.GEnt N G H ↔ (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H := by
  obtain ⟨νsk, σ, hS⟩ := exists_skolemPair hA
  exact ⟨fun h => (C.witness_characterization_with hA hN hS).1
      (Model.gEnt_inst_of_gEnt _ hS.mem (hA.inst_ground hS.mem) h),
    hM.gEnt_of_cons hA⟩

/-- Proposition 2 with Definition 11, for a monotone base. -/
theorem InstMonotone.incoherent_def11 {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    (C.baseWith e N).herbrand.Incoherent N G ↔ C.inc G := by
  obtain ⟨νsk, σ, hS⟩ := exists_skolemPair hA
  exact ⟨fun h => (C.incoherent_iff_inc_with hA hS).1
      (Model.incoherent_inst_of_incoherent _ hS.mem (hA.inst_ground hS.mem) h),
    hM.incoherent_of_inc hA.hG⟩

/-- **The general theorem with Definition 11 in antecedent position**, for a monotone base:
`G ⊨ H` in the fit models iff (`e` and `G` is incoherent) or `Cons(G)` simply entails `H`.
Theorem 2 is the case of a regime with `e := True`. -/
theorem InstMonotone.general_def11 {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : e ∨ N.Nonempty) :
    FitEnt (C.baseWith e N) G H ↔ (e ∧ C.inc G) ∨ SimpleEntails (C.cons G) H :=
  (recovery (C.baseWith e N) hA.hG hA.hH).trans (hM.gEnt_def11 hA hN)

/-! ## The bridge: the two readings of the antecedent agree -/

/-- **The bridge, in the Herbrand model.**  On a monotone base, reading the antecedent by
Definition 11 and reading it through its Skolemization give the same verdict: both are the
right-hand side of the general theorem. -/
theorem InstMonotone.gEnt_iff_skolem {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : e ∨ N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.GEnt N G H ↔
      (C.baseWith e N).herbrand.GEnt N (G.inst νsk) H :=
  (hM.gEnt_def11 hA hN).trans (C.witness_characterization_with hA hN hS).symm

/-- The bridge for incoherence. -/
theorem InstMonotone.incoherent_iff_skolem {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ) :
    (C.baseWith e N).herbrand.Incoherent N G ↔
      (C.baseWith e N).herbrand.Incoherent N (G.inst νsk) :=
  (hM.incoherent_def11 hA).trans (C.incoherent_iff_inc_with hA hS).symm

/-- **The bridge, in the fit models.** -/
theorem InstMonotone.fitEnt_iff_skolem {e : Prop} (hM : C.InstMonotone)
    {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) (hN : e ∨ N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    FitEnt (C.baseWith e N) G H ↔ FitEnt (C.baseWith e N) (G.inst νsk) H :=
  (hM.general_def11 hA hN).trans (C.general_with hA hN hS).symm

end ConsBase

/-! ## Regimes: Lemma 7, Proposition 2, Theorem 2 and Corollary 1 -/

namespace Regime
variable (R : Regime Iri Lit Bn V)

/-- The base of a regime is monotone and invariant under instance mappings. -/
theorem consBase_instMonotone : R.consBase.InstMonotone where
  cons_mono := fun h => R.clPos_mono h
  inc_mono := fun h hi => R.inconsistent_mono h hi
  cons_inst := fun ν X => R.clPos_map (fixesLV_subst V ν) X
  inc_inst := fun ν _ hi => R.inconsistent_map (fixesLV_subst V ν) hi

/-- `B_R` is the exploding base of `cl_R` and `R`-inconsistency. -/
theorem base_eq_baseWith : R.base N = R.consBase.baseWith True N :=
  Base.ext_rel fun Γ Δ => by
    show (R.Inconsistent Γ ∨ (Δ ∩ R.clPos Γ).Nonempty) ↔
      ((Δ ∩ R.clPos Γ).Nonempty ∨ (R.Inconsistent Γ ∧ (True ∨ Δ = ∅)))
    rw [true_or, and_true, or_comm]

/-- Over `B_R`, Definition 11 and the Skolem reading of the antecedent agree on every
graph. -/
theorem fitEnt_iff_skolem {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) :
    FitEnt (R.base N) G H ↔ FitEnt (R.base N) (G.inst νsk) H := by
  rw [R.base_eq_baseWith]
  exact R.consBase_instMonotone.fitEnt_iff_skolem hA (Or.inl trivial) hS

end Regime

variable (R : Regime Iri Lit Bn V)

/-- **Lemma 7 (Witness characterization).**  The general theorem in the Herbrand model, at
the monotone base of a regime with explosion. -/
theorem witness_characterization {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    (R.base N).herbrand.GEnt N G H ↔ R.Entails G H := by
  rw [R.base_eq_baseWith]
  refine (R.consBase_instMonotone.gEnt_def11 (e := True) hA (Or.inl trivial)).trans ?_
  show (True ∧ R.Inconsistent G) ∨ SimpleEntails (R.clPos G) H ↔
    R.Inconsistent G ∨ SimpleEntails (R.clPos G) H
  rw [true_and]

/-- **Proposition 2 (Incoherence recovery).** -/
theorem incoherence_recovery {G : Graph Iri Lit Bn} (hA : Admissible N G ∅ V) :
    (R.base N).herbrand.Incoherent N G ↔ R.Inconsistent G := by
  rw [R.base_eq_baseWith]
  exact R.consBase_instMonotone.incoherent_def11 (e := True) hA

/-- **Theorem 2 (Closure regimes).** Implication in the models fit for `B_R` is `R`-entailment. -/
theorem closure_regimes {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    FitEnt (R.base N) G H ↔ R.Entails G H :=
  (recovery (R.base N) hA.hG hA.hH).trans (witness_characterization R hA)

/-- **Corollary 1 (Simple RDF entailment).** -/
theorem simple_entailment_recovery {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H (∅ : Set Iri)) :
    FitEnt ((emptyRegime Iri Lit Bn ∅).base N) G H ↔ SimpleEntails G H :=
  (closure_regimes _ hA).trans (emptyRegime_entails_iff ∅ G H)

/-- Corollary 1, second half, via Lemma 1. -/
theorem simple_entailment_recovery_std {G H : Graph Iri Lit Bn} (hG : G.Standard)
    (hA : Admissible N G H (∅ : Set Iri)) :
    FitEnt ((emptyRegime Iri Lit Bn ∅).base N) G H ↔ SimpleEntailsStd G H :=
  (simple_entailment_recovery hA).trans (simpleEntails_iff_std hG)

/-- Theorem 2's right-hand side does not mention `N`: the verdict is the same for every
admissible `N`. -/
theorem fitEnt_independent_of_N {N N' : Set (Term Iri Lit Bn)} {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) (hA' : Admissible N' G H V) :
    FitEnt (R.base N) G H ↔ FitEnt (R.base N') G H := by
  rw [closure_regimes R hA, closure_regimes R hA']

/-- In the Herbrand model of `B_R`, a pair of ground graphs over `N` is a good implication
iff `Γ` is `R`-inconsistent or `Δ` meets `cl_R(Γ)`. -/
theorem Regime.mem_frame_iff {Γ Δ : Graph Iri Lit Bn} (hΓ : Γ ⊆ Lex N) (hΔ : Δ ⊆ Lex N) :
    (Γ, Δ) ∈ (R.base N).frame ↔ R.Inconsistent Γ ∨ (Δ ∩ R.clPos Γ).Nonempty :=
  (R.base N).mem_frame_iff hΓ hΔ

/-- On an `R`-consistent graph, Definition 11 over the explosive base `B_R` and the Skolem
reading over the non-exploding base give the same verdicts. -/
theorem Regime.fitEnt_skolem_iff {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    (hN : N.Nonempty) {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) (hcons : ¬ R.Inconsistent G) :
    FitEnt (R.base N) G H ↔ FitEnt (R.consBase.base N) (G.inst νsk) H := by
  rw [closure_regimes R hA, R.consBase.general hA hN hS]
  show R.Inconsistent G ∨ SimpleEntails (R.clPos G) H ↔ SimpleEntails (R.clPos G) H
  exact ⟨fun h => h.resolve_left hcons, Or.inr⟩

end ISRDF
