import ISRDF.Semantics

/-!
# Implication-Space Semantics for RDF — Skolemization

Everything about blank nodes that the recovery results need, stated for graphs alone: no
model, no base and no closure appears in this file.

* `Admissible` is Definition 12.
* `SkolemPair` and `exists_skolemPair` are Lemma 5: an admissible `N` provides a
  Skolemization `ν_sk` of `G` and a map `σ` that undoes it.
* `witness_coordinate'` is Lemma 4.
* `SkolemPair.simpleEntails_iff` is what the later proofs use, and the only thing they use:
  **an instance of `H` over `N` lies in the Skolemization of `X` iff `X` simply entails
  `H`**, for any `X` whose terms come from `G` and `V`.
-/

set_option autoImplicit false

namespace ISRDF

variable {Iri Lit Bn : Type} {V : Set Iri} {N : Set (Term Iri Lit Bn)}

/-- Definition 12: `N` is admissible for `G`, `H` and a regime over `V`. -/
structure Admissible (N : Set (Term Iri Lit Bn)) (G H : Graph Iri Lit Bn) (V : Set Iri) : Prop where
  names : ∀ x ∈ N, Term.IsName x
  hG : G.names ⊆ N
  hH : H.names ⊆ N
  hV : ∀ v ∈ V, Term.iri v ∈ N
  skolem : ∃ sk : Bn → Iri, Set.InjOn sk G.bnodes ∧ ∀ b ∈ G.bnodes,
    Term.iri (sk b) ∈ N ∧ Term.iri (sk b) ∉ G.names ∪ H.names ∪ ((fun v => Term.iri v) '' V)

/-- An instance of `G` over an admissible `N` is ground. -/
theorem Admissible.inst_ground {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {ν : Bn → Term Iri Lit Bn} (hν : ν ∈ IMap N G) : (G.inst ν).Ground :=
  Graph.ground_of_over (G.inst ν) hA.names
    ((Graph.subset_lex_iff _).1 (Graph.inst_subset_lex hA.hG hν))

/-! ## Lemma 5: Skolemization -/

section Skolem
open Classical

/-- The map `σ` of Lemma 5: undo the Skolem IRIs on `S`, fix everything else. -/
noncomputable def skolemInv (sk : Bn → Iri) (S : Set Bn) (x : Term Iri Lit Bn) : Term Iri Lit Bn :=
  if h : ∃ b ∈ S, x = Term.iri (sk b) then Term.bnode h.choose else x

theorem skolemInv_of_not {sk : Bn → Iri} {S : Set Bn} {x : Term Iri Lit Bn}
    (h : ¬ ∃ b ∈ S, x = Term.iri (sk b)) : skolemInv sk S x = x := by
  simp [skolemInv, h]

theorem skolemInv_iri {sk : Bn → Iri} {S : Set Bn} (hinj : Set.InjOn sk S) {b : Bn} (hb : b ∈ S) :
    skolemInv sk S (Term.iri (sk b) : Term Iri Lit Bn) = Term.bnode b := by
  have h : ∃ b' ∈ S, Term.iri (sk b) = (Term.iri (sk b') : Term Iri Lit Bn) := ⟨b, hb, rfl⟩
  simp only [skolemInv, h, dite_true]
  congr 1
  have hc := h.choose_spec
  exact (hinj hc.1 hb (Term.iri.inj hc.2).symm)

theorem skolemInv_bnode (sk : Bn → Iri) (S : Set Bn) (b : Bn) :
    skolemInv sk S (Term.bnode b : Term Iri Lit Bn) = Term.bnode b :=
  skolemInv_of_not (by rintro ⟨_, _, h⟩; cases h)

theorem skolemInv_lit (sk : Bn → Iri) (S : Set Bn) (l : Lit) :
    skolemInv sk S (Term.lit l : Term Iri Lit Bn) = Term.lit l :=
  skolemInv_of_not (by rintro ⟨_, _, h⟩; cases h)

end Skolem

/-- The data of Lemma 5: a Skolemization `ν_sk` of `G` over `N` and a map `σ` fixing
`L ∪ V` and the terms of `H`, each undoing the other on the terms of `G`. -/
structure SkolemPair (N : Set (Term Iri Lit Bn)) (V : Set Iri) (G H : Graph Iri Lit Bn)
    (νsk : Bn → Term Iri Lit Bn) (σ : Term Iri Lit Bn → Term Iri Lit Bn) : Prop where
  /-- `ν_sk` is an instance mapping of `G` over `N`. -/
  mem : νsk ∈ IMap N G
  /-- `σ` fixes `L ∪ V`. -/
  fixes : FixesLV V σ
  /-- `σ` fixes the terms of `H`. -/
  fixH : ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x
  /-- `σ` undoes `ν_sk` on the terms of `G`. -/
  undo : ∀ t ∈ G, ∀ x ∈ t.terms, σ (Term.subst νsk x) = x
  /-- `ν_sk` undoes `σ` on the terms of `ν_sk(G)`. -/
  redo : ∀ t ∈ G.inst νsk, ∀ x ∈ t.terms, Term.subst νsk (σ x) = x

/-- **Lemma 5 (Skolemization).** An admissible `N` provides a `SkolemPair`. -/
theorem exists_skolemPair {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    ∃ (νsk : Bn → Term Iri Lit Bn) (σ : Term Iri Lit Bn → Term Iri Lit Bn),
      SkolemPair N V G H νsk σ := by
  obtain ⟨sk, hinj, hsk⟩ := hA.skolem
  have h5 : ∀ t ∈ G, ∀ x ∈ t.terms,
      skolemInv sk G.bnodes
        (Term.subst (fun b => (Term.iri (sk b) : Term Iri Lit Bn)) x) = x := by
    intro t ht x hx
    cases x with
    | bnode b =>
      simp only [Term.subst_bnode]
      exact skolemInv_iri hinj ⟨t, ht, hx⟩
    | iri a =>
      simp only [Term.subst_iri]
      apply skolemInv_of_not
      rintro ⟨b, hb, h⟩
      exact (hsk b hb).2 (Or.inl (Or.inl ⟨trivial, t, ht, h ▸ hx⟩))
    | lit a =>
      simp only [Term.subst_lit]
      exact skolemInv_lit _ _ _
  refine ⟨fun b => Term.iri (sk b), skolemInv sk G.bnodes,
    ⟨fun b hb => (hsk b hb).1, ?_, ?_, h5, ?_⟩⟩
  · refine ⟨fun l => skolemInv_lit _ _ _, fun v hv => skolemInv_of_not ?_⟩
    rintro ⟨b, hb, h⟩
    exact (hsk b hb).2 (Or.inr ⟨v, hv, h⟩)
  · intro t ht x hx
    cases x with
    | bnode b => exact skolemInv_bnode _ _ _
    | lit a => exact skolemInv_lit _ _ _
    | iri a =>
      apply skolemInv_of_not
      rintro ⟨b, hb, h⟩
      exact (hsk b hb).2 (Or.inl (Or.inr ⟨trivial, t, ht, h ▸ hx⟩))
  · rintro _ ⟨t, ht, rfl⟩ x hx
    obtain ⟨y, hy, rfl⟩ := (Triple.mem_terms_map _ _).1 hx
    rw [h5 t ht y hy]

namespace SkolemPair
variable {G H : Graph Iri Lit Bn} {νsk : Bn → Term Iri Lit Bn}
  {σ : Term Iri Lit Bn → Term Iri Lit Bn}

/-- `σ` undoes the Skolemization of any graph whose terms come from `G` and `V`. -/
theorem unskolem_inst (hS : SkolemPair N V G H νsk σ) {X : Graph Iri Lit Bn}
    (hX : X.terms ⊆ G.terms ∪ ((fun v => Term.iri v) '' V)) :
    Graph.mapT σ (X.inst νsk) = X := by
  rw [Graph.inst, Graph.mapT_mapT]
  apply Graph.mapT_eq_self
  intro t ht x hx
  rcases hX ⟨t, ht, hx⟩ with ⟨t', ht', hx'⟩ | ⟨v, hv, hveq⟩
  · exact hS.undo t' ht' x hx'
  · rw [← hveq]
    exact hS.fixes.2 v hv

/-- `σ` undoes the Skolemization of `G`. -/
theorem back {N : Set (Term Iri Lit Bn)} {V : Set Iri} {G H : Graph Iri Lit Bn}
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V G H νsk σ) : Graph.mapT σ (G.inst νsk) = G :=
  hS.unskolem_inst Set.subset_union_left

/-- `ν_sk` undoes `σ` on any triple whose terms come from `ν_sk(G)` and `V`. -/
theorem subst_unskolem (hS : SkolemPair N V G H νsk σ) {t : Triple (Term Iri Lit Bn)}
    (ht : ∀ x ∈ t.terms, x ∈ (G.inst νsk).terms ∨ ∃ v ∈ V, x = Term.iri v) :
    (t.map σ).map (Term.subst νsk) = t := by
  rw [Triple.map_map]
  apply Triple.map_eq_self
  intro x hx
  rcases ht x hx with ⟨t', ht', hx'⟩ | ⟨v, hv, hveq⟩
  · exact hS.redo t' ht' x hx'
  · show Term.subst νsk (σ x) = x
    rw [hveq, hS.fixes.2 v hv]
    rfl

end SkolemPair

/-- Lemma 5 in the form of the note: `ν_sk` is an instance mapping of `G` over `N`, `σ`
fixes `L ∪ V` and the terms of `H`, and `σ(ν_sk(G)) = G`. -/
theorem skolemization {G H : Graph Iri Lit Bn} (hA : Admissible N G H V) :
    ∃ (νsk : Bn → Term Iri Lit Bn) (σ : Term Iri Lit Bn → Term Iri Lit Bn),
      νsk ∈ IMap N G ∧ FixesLV V σ ∧ Graph.mapT σ (G.inst νsk) = G ∧
      (∀ t ∈ H, ∀ x ∈ t.terms, σ x = x) := by
  obtain ⟨νsk, σ, hS⟩ := exists_skolemPair hA
  exact ⟨νsk, σ, hS.mem, hS.fixes, hS.back, hS.fixH⟩

/-! ## Lemma 4: the witness coordinate -/

/-- `σ(μ(H)) = (σ ∘ μ)(H)` when `σ` fixes the names of `H`. -/
theorem Graph.mapT_inst_of_fixes {H : Graph Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hσ : ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x) (μ : Bn → Term Iri Lit Bn) :
    Graph.mapT σ (H.inst μ) = H.inst (fun b => σ (μ b)) := by
  simp only [Graph.inst, Graph.mapT, Set.image_image]
  apply Set.image_congr
  intro t ht
  rw [Triple.map_map]
  apply Triple.map_congr
  intro x hx
  cases x with
  | bnode b => rfl
  | iri a => simp only [Function.comp, Term.subst_iri]; exact hσ t ht _ hx
  | lit a => simp only [Function.comp, Term.subst_lit]; exact hσ t ht _ hx

/-- **Lemma 4 (Witness coordinate)**, for any `X` whose terms come from `G` and `V`: if
`μ₀(H) ⊆ X` and `ν₀` is an instance mapping of `G` over `N`, then `ν₀ ∘ μ₀` is an instance
mapping of `H` over `N`. -/
theorem witness_coordinate' {G H : Graph Iri Lit Bn} (hA : Admissible N G H V)
    {X : Graph Iri Lit Bn} (hX : X.terms ⊆ G.terms ∪ ((fun v => Term.iri v) '' V))
    {μ₀ : Bn → Term Iri Lit Bn} (hμ₀ : H.inst μ₀ ⊆ X) {ν₀ : Bn → Term Iri Lit Bn}
    (hν₀ : ν₀ ∈ IMap N G) :
    (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H := by
  intro b hb
  obtain ⟨t, ht, hbt⟩ := hb
  have hmem : μ₀ b ∈ X.terms :=
    ⟨_, hμ₀ ⟨t, ht, rfl⟩, (Triple.mem_terms_map _ _).2 ⟨_, hbt, rfl⟩⟩
  rcases hX hmem with ⟨t', ht', hx⟩ | ⟨v, hv, hveq⟩
  · cases hμ : μ₀ b with
    | bnode b' =>
      rw [hμ] at hx
      simp only [hμ, Term.subst_bnode]
      exact hν₀ b' ⟨t', ht', hx⟩
    | iri a =>
      rw [hμ] at hx
      simp only [hμ, Term.subst_iri]
      exact hA.hG ⟨trivial, t', ht', hx⟩
    | lit a =>
      rw [hμ] at hx
      simp only [hμ, Term.subst_lit]
      exact hA.hG ⟨trivial, t', ht', hx⟩
  · show Term.subst ν₀ (μ₀ b) ∈ N
    rw [← hveq]
    simp only [Term.subst_iri]
    exact hA.hV v hv

/-- Lemma 4 in the form of the note, at `X = cl_R(G) \ {⊥}`. -/
theorem witness_coordinate (R : Regime Iri Lit Bn V) {G H : Graph Iri Lit Bn}
    (hA : Admissible N G H V) {μ₀ : Bn → Term Iri Lit Bn} (hμ₀ : H.inst μ₀ ⊆ R.clPos G)
    {ν₀ : Bn → Term Iri Lit Bn} (hν₀ : ν₀ ∈ IMap N G) :
    (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H :=
  witness_coordinate' hA (R.terms_clPos_subset G) hμ₀ hν₀

/-! ## Skolemization and simple entailment -/

/-- **Skolemization and simple entailment.** Let `X` be a graph whose terms come from `G`
and `V`.  Some instance of `H` over `N` lies in the Skolemization of `X` iff `X` simply
entails `H`.

From left to right, apply `σ`: it fixes `H` and undoes the Skolemization of `X`.  From right
to left, Skolemize the witness: by Lemma 4 the result is an instance mapping over `N`. -/
theorem SkolemPair.simpleEntails_iff {G H : Graph Iri Lit Bn} {νsk : Bn → Term Iri Lit Bn}
    {σ : Term Iri Lit Bn → Term Iri Lit Bn} (hS : SkolemPair N V G H νsk σ)
    (hA : Admissible N G H V) {X : Graph Iri Lit Bn}
    (hX : X.terms ⊆ G.terms ∪ ((fun v => Term.iri v) '' V)) :
    (∃ μ ∈ IMap N H, H.inst μ ⊆ X.inst νsk) ↔ SimpleEntails X H := by
  constructor
  · rintro ⟨μ, -, hμ⟩
    refine ⟨fun b => σ (μ b), ?_⟩
    calc H.inst (fun b => σ (μ b)) = Graph.mapT σ (H.inst μ) :=
          (Graph.mapT_inst_of_fixes hS.fixH μ).symm
      _ ⊆ Graph.mapT σ (X.inst νsk) := Graph.mapT_mono σ hμ
      _ = X := hS.unskolem_inst hX
  · rintro ⟨μ₀, hμ₀⟩
    refine ⟨fun b => Term.subst νsk (μ₀ b), witness_coordinate' hA hX hμ₀ hS.mem, ?_⟩
    rw [← Graph.inst_inst]
    exact Graph.inst_mono νsk hμ₀

end ISRDF
